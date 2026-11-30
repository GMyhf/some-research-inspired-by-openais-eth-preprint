import PhysicalCountPrefix
import CP74CanonicalCountTrim

namespace SharpETH.Ordinary
open Paper7.NativeDfsControl.Files

/-- Canonicalize the actual little-endian output, after supplying the
measured number of variables absent from the contracted graph. -/
theorem shifted_count_printer {α : Type} (src : α → Word)
    (u : α → ℕ) (coefficient : α → Word)
    (unused : Prints src (fun i => tally (u i)))
    (read : Prints src coefficient) :
    Prints src (fun i => SharpETH.Output.countWord (2^(u i)*SharpETH.Output.value (coefficient i))) := by
  let shifted := fun i => List.replicate (u i) false ++ coefficient i
  have trim := SharpETH.PortTrim.CP74.canonical_count_printer.reindex shifted
  apply ((unused_shift_file src u coefficient unused read).then_ trim).congr
  intro i
  simp only [Function.comp_apply,shifted,SharpETH.Output.prepend_zero_value]

#print axioms shifted_count_printer
end SharpETH.Ordinary
