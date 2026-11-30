import Paper7.OrdinaryMenuRepeatedRows
import Paper7.DegreeThreeRegularComplete

/-! The ordinary parsimonious matrix reduction can be required to emit
at least any fixed number of vertices on every input. The original planar
three-regular construction receives the same positive exact-one table
with repeated constraints. Its connector index certifies its true size. -/
noncomputable section
namespace Paper7.OrdinaryMenuDiagonal.LargeHamiltonian
open DegreeThreeHamiltonian NativeDfsControl NativeDfsControl.Files NativeValueOracle
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open scoped Classical

def expanded (extra:ℕ) (a:ExactVerifier.Target) (pos:0<a.m):ExactVerifier.Target:=
  ⟨a.n,a.m+extra,RepeatedRows.repeat_ a.T extra pos⟩

theorem size (extra:ℕ) (a:ExactVerifier.Target) (pos:0<a.m):
    extra≤(Regular.Matrix.host (expanded extra a pos)).graph.n:=by
  have bound:=Regular.Matrix.small (expanded extra a pos) 0
  change a.n*2+((a.m+extra)*12+0)<(Regular.Matrix.old (expanded extra a pos)).n at bound
  change _≤(Regular.Matrix.old (expanded extra a pos)).n+1
  omega

theorem parsimonious (extra:ℕ) {f:Input→ℕ} (hf:SharpP f):
    ∃a:Input→SharpMembership.Host,Prints Fields.bits (fun x=>(a x).raw) ∧
      ∀x,extra≤(a x).graph.n ∧ Regular.Matrix.admissible (a x) ∧ Nat.card (a x).Cycles=f x:=by
  obtain ⟨V,b,d,counted⟩:=hf
  let src:=ExactVerifier.target V b d
  let nonempty_:=Regular.Matrix.rows V b d
  let large:=fun x:Input=>expanded extra (src x) (nonempty_ x)
  have files:Prints Fields.bits (fun x=>(large x).raw):=
    Capped.totalize (RepeatedRows.written (fun x=>(src x).T) extra nonempty_ (ExactVerifier.original V b d).computes)
  refine ⟨fun x=>Regular.Matrix.host (large x),files.then_ ((Capped.totalize Regular.Matrix.physical).reindex large),?_⟩
  intro x
  have live:(large x).T.Live:=RepeatedRows.live (src x).T extra (nonempty_ x) (ExactVerifier.live V b d x)
  have pos:0<(large x).m:=Nat.add_pos_left (nonempty_ x) extra
  obtain ⟨good,⟨eq_⟩⟩:=Regular.Matrix.original_table (large x) live pos
  exact ⟨size ..,good,(Nat.card_congr eq_.symm).trans ((Nat.card_congr (RepeatedRows.sameModels (src x).T extra (nonempty_ x))).trans
    ((ExactVerifier.counted V b d x).trans (counted x).symm))⟩
end Paper7.OrdinaryMenuDiagonal.LargeHamiltonian
#print axioms Paper7.OrdinaryMenuDiagonal.LargeHamiltonian.size
#print axioms Paper7.OrdinaryMenuDiagonal.LargeHamiltonian.parsimonious
