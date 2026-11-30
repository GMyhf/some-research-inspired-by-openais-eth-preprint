import Paper7.NormalBarrierQuotientBound
import Paper7.NormalBarrierDegreeReduction

/-! The same two-records-per-fresh-input shared DAG used by the degree
reduction is a uniform UNSAT reduction for fixed minimum quotient rank.
Every period of a nonempty padded instance vanishes on every fresh bit. -/

namespace Paper7.NormalBarrier.QuotientRecovery
open QuadraticVerifier TraceSlices LinearMap TruthComposition

def padFresh (C : X w → Bool) (d : ℕ) (x : X (w+d)) : Bool :=
  C (x ∘ Fin.castAdd d) && (List.finRange d).all (fun j => x (Fin.natAdd w j)=1)

theorem padFresh_true (C : X w → Bool) (d : ℕ) (x : X (w+d)) :
    padFresh C d x=true ↔ C (x ∘ Fin.castAdd d)=true ∧ ∀j,x (Fin.natAdd w j)=1 := by
  simp [padFresh,List.all_eq_true]

def freshProjection (w d : ℕ) : X (w+d) →ₗ[F] X d := LinearMap.pi (fun j => LinearMap.proj (Fin.natAdd w j))

theorem nonempty_rank (C : X w → Bool) (d : ℕ) (x : X w) (yes : C x=true) : d≤dimension (padFresh C d) := by
  let g := padFresh C d
  let L := freshProjection w d
  let y := Fin.append x (fun _ : Fin d => (1:F))
  have accept : g y=true := (padFresh_true ..).mpr ⟨by simpa [y,Function.comp_def] using yes,by simp [y]⟩
  have included : periods g≤ker L := by
    intro v per
    have hit : g (y+v)=true := ((true_period g v).mp per y).trans accept
    have one := ((padFresh_true ..).mp hit).2
    apply mem_ker.mpr
    funext j
    have eq := one j
    simp only [Pi.add_apply,y,Fin.append_right] at eq
    exact add_left_cancel (eq.trans (add_zero (1:F)).symm)
  have onto : Function.Surjective L := by
    intro z
    exact ⟨Fin.append 0 z,funext (fun j => Fin.append_right _ _ j)⟩
  have rk := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto,finrank_top,Module.finrank_fin_fun] at rk
  have whole := (periods g).finrank_quotient_add_finrank (R:=F)
  have bound := Submodule.finrank_mono included
  change d≤Module.finrank F ((X (w+d))⧸periods g)
  omega

theorem pad_rank_iff (C : X w → Bool) (r : ℕ) : dimension (padFresh C (r+1))≤r ↔ ∀x,C x=false := by
  constructor
  · intro small x; cases eq : C x with
    | false => rfl
    | true => have high := nonempty_rank C (r+1) x eq; omega
  · intro all
    let L : X (w+(r+1)) →ₗ[F] X 0 := 0
    have shape : padFresh C (r+1)=(fun _ : X 0 => false) ∘ L := by funext x; simp [padFresh,all]
    exact (smallest _ L _ shape).trans (Nat.zero_le _)

def circuitPredicate (C : Circuit (Fin w)) (x : X w) := C.eval (fun i => decide (x i=1))

def paddedPredicate (C : Circuit (Fin w)) (r : ℕ) (x : X (w+(r+1))) :=
  (DegreeRecognition.reduction r C).eval (Sum.elim (fun i => decide (x (Fin.castAdd (r+1) i)=1))
    (fun j => decide (x (Fin.natAdd w j)=1)))

theorem compiled_pad (C : Circuit (Fin w)) (r : ℕ) : paddedPredicate C r=padFresh (circuitPredicate C) (r+1) := by
  funext x
  unfold paddedPredicate DegreeRecognition.reduction
  rw [DegreeRecognition.appendFresh_eval]
  unfold padFresh circuitPredicate
  simp only [Sum.elim_inr,Function.comp_apply]
  congr 1
  unfold Circuit.eval
  rw [QuadraticVerifier.SelectedSamples.renameProgram_value]
  rfl

theorem unsat_reduction (C : Circuit (Fin w)) (r : ℕ) :
    (DegreeRecognition.reduction r C).length=C.length+2*(r+1) ∧
    (dimension (paddedPredicate C r)≤r ↔ ∀x : Fin w → Bool,C.eval x=false) := by
  refine ⟨DegreeRecognition.reduction_length ..,?_⟩
  rw [compiled_pad,pad_rank_iff]
  constructor
  · intro all x
    let v : X w := fun i => if x i then 1 else 0
    have repr : (fun i => decide (v i=1))=x := by funext i; cases h:x i <;> simp [v,h]
    simpa only [circuitPredicate,repr] using all v
  · exact fun all x => all _

end Paper7.NormalBarrier.QuotientRecovery

#print axioms Paper7.NormalBarrier.QuotientRecovery.nonempty_rank
#print axioms Paper7.NormalBarrier.QuotientRecovery.unsat_reduction
