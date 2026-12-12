import Supply
run_cmd do Lean.Elab.Command.elabPrintAxioms (← `(#print axioms EnincaVortex.Engine.scaled_weight))
run_cmd do Lean.Elab.Command.elabPrintAxioms (← `(#print axioms EnincaVortex.Engine.speed_bound))
run_cmd do Lean.Elab.Command.elabPrintAxioms (← `(#print axioms EnincaVortex.Engine.robust_weight))
run_cmd do Lean.Elab.Command.elabPrintAxioms (← `(#print axioms EnincaVortex.Engine.robust_speed))
run_cmd do Lean.Elab.Command.elabPrintAxioms (← `(#print axioms EnincaVortex.Engine.pressure_floor))
run_cmd do Lean.Elab.Command.elabPrintAxioms (← `(#print axioms EnincaVortex.Engine.margins))
