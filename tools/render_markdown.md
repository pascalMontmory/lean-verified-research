# render_markdown.py — copie de lecture

[Fichier original](render_markdown.py) · SHA-256 : `d4b460d26d72d4050ccdd1594e84bd7d68a403fe2474328c31ef624bbd6a459a`.

Copie intégrale pour la relecture documentaire. Le fichier original reste la référence.

````python
#!/usr/bin/env python3
"""Generate readable companions without changing the checked Lean sources.

Run from any directory. --check compares expected Markdown with existing files.
Only Python's standard library is needed; no Lean compilation or network access.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]


def sha(data):
    return hashlib.sha256(data).hexdigest()


def relative(source, destination):
    return os.path.relpath(ROOT / destination, (ROOT / source).parent)


def rebase(text, old, new, pending=()):
    def replace(match):
        label, target = match.groups()
        if '://' in target or target.startswith(('mailto:', '#')):
            return match.group(0)
        path, sep, fragment = target.partition('#')
        resolved = (ROOT / old).parent.joinpath(path).resolve()
        if not resolved.is_file() and resolved not in pending:
            return match.group(0)
        # Guide links point to Markdown companions for machine readers.
        if resolved.suffix == '.lean':
            resolved = resolved.with_suffix('.md')
            sep, fragment = '', ''
        link = os.path.relpath(resolved, (ROOT / new).parent)
        return f'[{label}]({link}{sep}{fragment})'
    return re.sub(r'\[([^\]\n]+)\]\(([^)\n]+)\)', replace, text)


def build():
    receipt = json.loads((ROOT / 'verification/latest.json').read_text())
    if receipt['status'] != 'passed' or receipt['exit_code'] != 0:
        raise ValueError('A successful complete receipt is required')
    for path, digest in receipt['source_hashes'].items():
        if sha((ROOT / path).read_bytes()) != digest:
            raise ValueError(f'Checked source changed: {path}')
    catalogue = json.loads((ROOT / 'lean/declarations.json').read_text())['groups']
    namespaces = json.loads((ROOT / 'lean/programs.json').read_text())['namespaces']
    by_file = {}
    for group in catalogue:
        by_file.setdefault(group['file'], []).append(group)
    result, index = {}, []
    for path, digest in receipt['source_hashes'].items():
        if not path.endswith('.lean'):
            continue
        source = (ROOT / path).read_text()
        if sha(source.encode()) != digest:
            raise ValueError(f'Source cannot be mirrored byte-for-byte as UTF-8: {path}')
        target = str(Path(path).with_suffix('.md'))
        groups = by_file.get(path, [])
        names = [name for group in groups for name in group['declarations']]
        n = len(names)
        module = str(Path(path).relative_to('lean').with_suffix(''))
        link = relative(target, path)
        guide = ''
        if groups:
            domain = groups[0]['program_id']
            guide = f' · [Formules et portée]({relative(target, "docs/" + domain + ".md")})'
        text = f'# {module} — source et preuves en Markdown\n\n'
        text += f'[Source Lean]({link}){guide} · [Reçu de vérification]({relative(target, "verification/README.md")})\n\n'
        text += 'Ce document contient **la source complète**, déclarations, hypothèses et preuves, '
        text += 'pour les lecteurs qui accèdent aux fichiers Markdown mais pas aux fichiers `.lean`. '
        text += 'Le bloc ci-dessous est une copie exacte du fichier source ; ce changement de format '
        text += "n'ajoute aucune preuve.\n\n"
        text += f'- SHA-256 de la source : `{digest}`.\n'
        text += f'- Déclarations de ce fichier dans le catalogue : **{n}**.\n'
        text += f'- Recompilation et audit du projet terminés : `{receipt["finished_at"]}`.\n\n'
        if not n:
            text += "Ce fichier est un point d'entrée, une configuration ou le pilote d'audit ; "
            text += "il n'ajoute pas de déclaration au compteur.\n\n"
        if groups:
            text += '## Énoncés indexés\n\n'
            text += '\n'.join(f'- `{name}`' for name in names) + '\n\n'
            text += '## Portée enregistrée\n\n'
            scopes = list(dict.fromkeys(group['scope'] for group in groups if group.get('scope')))
            # Scope metadata is plain prose, not Markdown: e.g. D0[G](p)
            # must not accidentally become a link to a file named p.
            scopes = [re.sub(r'([\\`*_{}\[\]<>])', r'\\\1', scope) for scope in scopes]
            text += '\n\n'.join(scopes) + '\n\n'
        text += 'Les commentaires de provenance et de réception sont conservés tels quels. '
        text += 'Leur contexte historique ne remplace pas le reçu actuel et ne constitue pas '
        text += 'une nouvelle admission scientifique.\n\n## Source intégrale\n\n'
        fence = '`' * max(4, max((len(m[0]) + 1 for m in re.finditer(r'`+', source)), default=0))
        text += f'{fence}lean\n{source}{fence}\n'
        result[target] = text
        index.append({'source': path, 'markdown': target, 'source_sha256': digest,
                      'declaration_count': n})

    rows = []
    for domain, namespace in namespaces.items():
        groups = [g for g in catalogue if g['program_id'] == domain]
        files = list(dict.fromkeys(g['file'] for g in groups))
        n = sum(len(g['declarations']) for g in groups)
        doc = f'docs/{domain}.md'
        old = (ROOT / doc).read_text()
        title = old.splitlines()[0].lstrip('# ')
        directory = ROOT / 'lean' / namespace
        if directory.is_dir():
            target = f'lean/{namespace}/README.md'
            overview = old.split('## Catalogue exhaustif des preuves')[0].strip()
            overview = rebase(overview, doc, target,
                             {(ROOT / path).resolve() for path in result})
            overview += '\n\n## Lecture complète sans ouvrir les fichiers Lean\n\n'
            overview += f'**{n} déclarations dans {len(files)} modules.** '
            overview += 'Chaque lien Markdown contient les énoncés et les preuves intégrales, '
            overview += 'avec la même empreinte que la source contrôlée.\n\n'
            overview += '| Module | Déclarations | Lecture Markdown | Source compilée |\n| --- | ---: | --- | --- |\n'
            for path in files:
                stem = Path(path).stem
                count = sum(len(g['declarations']) for g in groups if g['file'] == path)
                overview += f'| {stem} | {count} | [{stem}.md]({stem}.md) | [{stem}.lean]({stem}.lean) |\n'
            result[target] = overview
        else:
            target = f'lean/{namespace}.md'
        rows.append((title, namespace, n, target, doc))
    text = '# Preuves Lean — guides et lecture Markdown\n\n'
    text += '[Accueil](../README.fr.md) · [Portée des contrôles](../docs/proof-scope.md) · [Reçu lisible](../verification/README.md)\n\n'
    text += 'Chaque dossier de projet dispose de son README : formules, hypothèses, limites '
    text += 'et index des modules. Chaque fichier Lean possède aussi un compagnon `.md` '
    text += 'contenant sa source complète, pour permettre une relecture sans accès aux `.lean`.\n\n'
    text += '| Projet | Déclarations | Dossier ou source Markdown | Guide des formules |\n| --- | ---: | --- | --- |\n'
    for title, namespace, n, target, doc in rows:
        text += f'| {title} | {n} | [{namespace}]({relative("lean/README.md", target)}) | [Équations]({relative("lean/README.md", doc)}) |\n'
    text += '\n[Audit des axiomes : source complète](Audit.md) · [Configuration Lake](lakefile.md)\n\n'
    text += 'Une copie Markdown sert à la lecture. La compilation utilise toujours les fichiers `.lean`. '
    text += 'La cohérence de toutes les copies se contrôle par `python3 tools/render_markdown.py --check` depuis la racine.\n'
    result['lean/README.md'] = text
    result['docs/markdown-index.json'] = json.dumps({'schema_version': 1,
        'verification_receipt_sha256': sha((ROOT/'verification/latest.json').read_bytes()),
        'sources': index}, ensure_ascii=False, indent=2) + '\n'

    for path, language in [('scripts/verify.py', 'python'), ('scripts/lean_modules.py', 'python'),
                           ('verification/build.log', 'text'), ('verification/axioms.txt', 'text'),
                           ('verification/latest.json', 'json'),
                           ('tools/render_markdown.py', 'python')]:
        target = str(Path(path).with_suffix('.md'))
        source = (ROOT / path).read_text()
        fence = '`' * max(4, max((len(m[0]) + 1 for m in re.finditer(r'`+', source)), default=0))
        result[target] = (f'# {Path(path).name} — copie de lecture\n\n'
            f'[Fichier original]({Path(path).name}) · SHA-256 : `{sha(source.encode())}`.\n\n'
            'Copie intégrale pour la relecture documentaire. Le fichier original reste la référence.\n\n'
            f'{fence}{language}\n{source}{fence}\n')
    result['scripts/README.md'] = '''# Vérificateur — lecture et exécution

[Code complet du vérificateur en Markdown](verify.md) · [Analyse des modules en Markdown](lean_modules.md)

Ces copies permettent de relire les scripts sans ouvrir de fichier Python.
L'exécution reste `python3 scripts/verify.py` depuis la racine du dépôt.
Le [guide de reproduction](../docs/reproduction.md) décrit les dépendances épinglées ;
le [guide de portée](../docs/proof-scope.md) distingue les contrôles exécutés des travaux encore ouverts.
'''
    result['verification/README.md'] = f'''# Résultat de vérification — lecture Markdown

**PASS : {receipt['theorem_count']} déclarations, {receipt['module_count']} modules compilés dans un répertoire neuf.**

- Début : `{receipt['started_at']}`.
- Fin : `{receipt['finished_at']}`.
- Version : `{receipt['lean_version']}`.
- Axiomes autorisés : `propext`, `Classical.choice`, `Quot.sound`.

| Pièce | Lecture Markdown | Original |
| --- | --- | --- |
| Reçu complet, empreintes et dépendances | [latest.md](latest.md) | [latest.json](latest.json) |
| Journal complet | [build.md](build.md) | [build.log](build.log) |
| Axiomes de chaque déclaration | [axioms.md](axioms.md) | [axioms.txt](axioms.txt) |

Le reçu couvre les sources dont il contient les empreintes. La présentation Markdown
ne constitue pas une nouvelle compilation. Voir les [limites du contrôle](../docs/proof-scope.md)
et les [instructions de reproduction](../docs/reproduction.md).
'''
    result['docs/README.md'] = f'# Guides mathématiques des {len(rows)} projets\n\n'
    result['docs/README.md'] += '[Sources complètes en Markdown](../lean/README.md) · [Fidélité et limites](proof-scope.md) · [Reproduction](reproduction.md)\n\n'
    result['docs/README.md'] += '| Projet | Déclarations | Formules et hypothèses |\n| --- | ---: | --- |\n'
    for title, namespace, n, target, doc in rows:
        result['docs/README.md'] += f'| {title} | {n} | [Lire]({Path(doc).name}) |\n'
    result['docs/README.md'] += '\nLes preuves intégrales, les scripts et les journaux disposent de copies Markdown. '
    result['docs/README.md'] += 'Les index et reçus identifient les sources exactes contrôlées.\n'
    result['tools/README.md'] = '''# Outils documentaires

- [Générateur de copies Markdown : source lisible](render_markdown.md).
- [Illustration analytique PRNG](prng_research_figure.py) : produit les figures des modèles formels, pas des mesures de performance.

Depuis la racine :

```sh
python3 tools/render_markdown.py
python3 tools/render_markdown.py --check
```

Le générateur exige un reçu réussi et vérifie les empreintes des sources contrôlées.
Il ne compile pas Lean et ne remplace pas `scripts/verify.py`.
'''
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    outputs = build()
    mismatches = []
    for target, content in outputs.items():
        path = ROOT / target
        if args.check:
            if not path.is_file() or path.read_text() != content:
                mismatches.append(target)
        else:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(content)
    if mismatches:
        raise SystemExit('Stale Markdown copies: ' + ', '.join(mismatches))
    print(('Checked' if args.check else 'Generated') + f' {len(outputs)} Markdown/index files; verified source hashes match.')


if __name__ == '__main__':
    main()
````
