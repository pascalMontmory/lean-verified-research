#!/usr/bin/env python3
"""Illustrate the exact formulas in the three PRNG research-extension modules.

Run from any directory with Python 3 and Matplotlib installed. This figure is
expository; the Lean sources and axiom audit are the mathematical evidence.
No PRNG benchmark measurements or random simulations are used.
"""
from fractions import Fraction
from pathlib import Path
import math

import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt


def main():
    plt.rcParams.update({
        'font.family': 'DejaVu Sans', 'font.size': 10,
        'axes.spines.top': False, 'axes.spines.right': False,
        'svg.hashsalt': 'prng-lean-2026-12-09',
    })
    blue, orange = '#1768AC', '#C65A13'
    fig, axes = plt.subplots(1, 3, figsize=(13.5, 4.2))
    fig.subplots_adjust(left=.055, right=.985, bottom=.22, top=.79, wspace=.37)

    horizons = [2*m for m in range(1, 65)]
    axes[0].loglog(horizons, [float(Fraction(1, 8))]*len(horizons),
                  color=orange, linewidth=2.3, label='Repeated pair: 1/8')
    axes[0].loglog(horizons, [float(Fraction(1, 4*n)) for n in horizons],
                  color=blue, linewidth=2.3, label='IID reference: 1/(4N)')
    axes[0].set(title='Odd-lag pair laws miss the defect',
                xlabel='Even horizon N', ylabel='Mean-square error')
    axes[0].legend(frameon=False, loc='lower left', fontsize=9)
    axes[0].grid(alpha=.16)

    angles = [i/4 for i in range(361)]
    risks = [9/16*(math.cos(math.radians(t))+math.sin(math.radians(t)))**2
             for t in angles]
    axes[1].plot(angles, [1]*len(angles), color=blue, linewidth=2.3,
                 label='Old errors')
    axes[1].plot(angles, risks, color=orange, linewidth=2.3,
                 label='Modified errors')
    axes[1].scatter([0,45,90], [9/16,9/8,9/16], color=orange, zorder=3)
    axes[1].set(title='Separate gains can hide a joint loss',
                xlabel='Combination angle (degrees)', ylabel='Mean-square error',
                xticks=[0,45,90], ylim=(.45,1.22))
    axes[1].legend(frameon=False, loc='lower center', fontsize=9)
    axes[1].grid(alpha=.16)
    axes[1].text(.5, -.29, r'$a=\cos\theta,\ b=\sin\theta$',
                 transform=axes[1].transAxes, ha='center', fontsize=9)

    axes[2].bar([-.16,.84], [1,.5], width=.30, color=blue, label='Before')
    axes[2].bar([.16,1.16], [0,.5], width=.30, color=orange, label='After')
    axes[2].plot([.01,.31], [0,0], color=orange, linewidth=3, clip_on=False)
    axes[2].set(title='A better histogram can hide bias',
                xticks=[0,1], xticklabels=['Coarse Pearson','Full-state TV'],
                ylim=(0,1.22), ylabel='Exact discrepancy')
    axes[2].legend(frameon=False, loc='upper right', fontsize=9)
    axes[2].text(.16,.045,'0',ha='center',color=orange)
    axes[2].grid(axis='y', alpha=.16)

    fig.suptitle('TACM: three finite-law results checked in Lean',
                 fontsize=16, fontweight='bold', y=.98)
    fig.text(.5,.015,
             'Analytical illustrations of toy models, not measured PRNG performance. '
             'See LagBlindSpot, BenchmarkSpan and HistogramCamouflage.',
             ha='center', fontsize=9, color='#444444')
    out = Path(__file__).resolve().parents[1]/'docs/figures'
    out.mkdir(parents=True, exist_ok=True)
    fig.savefig(out/'prng-research-extensions.svg', metadata={'Date': None})
    fig.savefig(out/'prng-research-extensions.pdf',
                metadata={'CreationDate': None, 'ModDate': None,
                          'Title': 'TACM: three finite-law results checked in Lean'})
    plt.close(fig)
    print('Wrote SVG and PDF illustrations of the Lean-verified formulas.')


if __name__ == '__main__':
    main()
