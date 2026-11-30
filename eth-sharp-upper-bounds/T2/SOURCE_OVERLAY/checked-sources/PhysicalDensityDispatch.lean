import Mathlib.Data.Nat.Log
import Paper7.NativePublicNumberFiles
import Paper7.NativeDfsFileTerms
import Paper7.NativeDfsComparedFields
import Paper7.NativeDfsFiniteDispatch

/-! Physical density selection from existing exact unary field printers.
The selected solver's same-run cost is transported unchanged apart from
the polynomial tag/dispatch overhead. This is not either solver endpoint. -/
namespace SharpETH.Ordinary
open Paper7
open NativeDfsControl NativeDfsControl.Files NativeDfsControl.Routines
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open WordSimulation.MultiTape CounterCode.Stmt.Emitter

def officialDensity (n : ℕ) : ℕ := Nat.clog 2 (Nat.clog 2 n)
def officialSparse (n m : ℕ) : Bool := decide (m ≤ n * officialDensity n)

theorem print_density_tag {α : Type} (src : α → Word) (n m : α → ℕ)
    (hn : ∀ i, 2 ≤ n i) (readN : Prints src (fun i => tally (n i)))
    (readM : Prints src (fun i => tally (m i))) :
    Prints src (fun i => officialSparse (n i) (m i) :: src i) := by
  let L : α → ℕ := fun i => Nat.clog 2 (n i)
  have hL (i : α) : 0 < L i := Nat.clog_pos (by decide) (hn i)
  have logN : Prints src (fun i => tally (L i)) :=
    NativePublicNumbers.logarithm_from _ _ (fun i => lt_of_lt_of_le (by decide : 0 < (2 : ℕ)) (hn i)) readN
  have loglogN : Prints src (fun i => tally (officialDensity (n i))) :=
    NativePublicNumbers.logarithm_from _ L hL logN
  let vals : α → Fin 2 → ℕ := fun i => ![n i,officialDensity (n i)]
  have args (j : Fin 2) : Prints src (fun i => tally (vals i j)) := by
    fin_cases j
    · exact readN
    · exact loglogN
  let t : Term 2 := ((Term.var 0).times (.var 1)).plus (.constant 1)
  have cap : Prints src (fun i => tally (n i * officialDensity (n i) + 1)) :=
    (term src (by decide) vals args t).congr (by intro i; rw [show t.eval (vals i) =
      n i * officialDensity (n i)+1 by
        simp [t, vals, Term.plus, Term.eval, Bin.eval, Term.times_value]])
  have compare := (readM.both cap).then_ (lessThan (fun i => tally (m i))
    (fun i => tally (n i * officialDensity (n i) + 1)))
  apply (compare.append (copy src)).congr
  intro i
  simp [officialSparse,tally,Nat.lt_succ_iff]

theorem selected_run {α : Type} (src : α → Word) (n m : α → ℕ)
    (hn : ∀ i, 2 ≤ n i) (readN : Prints src (fun i => tally (n i)))
    (readM : Prints src (fun i => tally (m i))) (sparse dense : Routine) :
    ∃ Z : Routine, ∃ A a B b : ℕ, ∀ i (y : Word) (t W : ℕ),
      (if officialSparse (n i) (m i) then sparse else dense).takes (src i) y t W →
      let P := A*((src i).length+1)^a
      let Q := B*((src i).length+1)^b
      ∃ u ≤ P+1+Q+t, Z.takes (src i) y u (max P (Q+W)) := by
  obtain ⟨R,B,b,select⟩ := marked dense sparse
  obtain ⟨D,d,A,a,prepare⟩ := forward (print_density_tag src n m hn readN readM) R.device R.out
  refine ⟨⟨D,d⟩,A,a,B,b,?_⟩
  intro i y t W h
  dsimp only
  obtain ⟨q,hq,run⟩ := select _ _ _ _ _ h
  obtain ⟨u,hu,done⟩ := prepare i (Fields.word y) q _ run
  exact ⟨u,by omega,done⟩

#print axioms print_density_tag
#print axioms selected_run
end SharpETH.Ordinary

