import Paper7.DegreeThreeInitialNumbers
import Paper7.AlgebraBridgeOrdinaryFinite

/-! The initializer reads only the two actual unary dimension fields.
The only finite dispatch tables below have a fixed number of entries,
independent of every input formula. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.Initial
open NativeDfsControl NativeDfsControl.Files MainUniform MainUniform.Numbers MainUniform.SumDispatch
open PermissionBridgeOrdinary
attribute [local irreducible] Computes Prints

abbrev Header:=ℕ×ℕ
def header (p:Header):Word:=pair (tally p.1) (tally p.2)
theorem n_file:Numbers.N header Prod.fst:=(copy header).computes.first
theorem m_file:Numbers.N header Prod.snd:=(copy header).computes.second
theorem v_file:Numbers.N header (fun p=>Base.N p.1 p.2):=
  plus (mul n_file (const header 2)) (plus (mul m_file (const header 12)) (const header 3))
theorem e_file:Numbers.N header (fun p=>M p.1 p.2):=
  plus v_file (plus n_file (mul m_file (const header 6)))
theorem l_file:Numbers.N header (fun p=>L p.1 p.2):=plus n_file (mul m_file (const header 3))

theorem lookup {k:ℕ} (f:Fin k→ℕ) {α:Type} {s:α→Word} (i:α→Fin k)
    (address:Numbers.N s (fun x=>(i x).val)):Numbers.N s (fun x=>f (i x)):=by
  have fixed:Prints (fun j:Fin k=>tally j.val) (fun j=>tally (f j)):=
    finite_file _ _ (by
      intro a b h
      apply Fin.ext
      simpa only [tally,List.length_replicate] using congrArg List.length h)
  exact address.then_ (fixed.computes.reindex i)

end Paper7.DegreeThreeHamiltonian.Initial
#print axioms Paper7.DegreeThreeHamiltonian.Initial.lookup
