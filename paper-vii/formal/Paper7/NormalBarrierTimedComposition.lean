import Paper7.DenseTaperedBatch

/-! Two actual potentially exponential calls can be composed while
retaining a common time factor and polynomial visited space. The
intermediate length is derived from its real return trace. -/
noncomputable section
namespace Paper7.DensePacketRing.Timed
open NativeDfsControl NativeDfsControl.Files CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
variable {α : Type} {src mid out : α→Word} {gas fuel : α→ℕ}

theorem enlarge (h : Timed src out gas) (bound : ∀a,gas a≤fuel a) : Timed src out fuel := by
  obtain ⟨D,o,A,e,run_⟩:=h
  refine ⟨D,o,A,e,fun a=>?_⟩
  obtain ⟨t,small,ret⟩:=run_ a
  exact ⟨t,small.trans (Nat.mul_le_mul_right _ (bound a)),ret⟩

theorem sequence (first : Timed src mid gas) (second : Timed mid out gas)
    (pos : ∀a,0<gas a) : Timed src out gas := by
  obtain ⟨H,h,short⟩:=first.short_
  obtain ⟨D,o,A,e,go⟩:=first
  obtain ⟨V,r,B,b,post⟩:=second
  let P:=fun n:ℕ=>A*(n+1)^e
  let Q:=fun n:ℕ=>B*(H*(n+1)^h+1)^b
  have poly:PolyBound (fun n=>P n+1+Q n):=by
    dsimp only [P,Q]
    repeat' first | exact PolyBound.identity | apply PolyBound.constant | apply PolyBound.add | apply PolyBound.mul | apply PolyBound.pow
  obtain ⟨C,c,pay⟩:=poly
  refine ⟨call D o V,Preparation.slot o r,C,c,fun a=>?_⟩
  obtain ⟨t,ht,left⟩:=go a
  obtain ⟨u,hu,right⟩:=post a
  obtain ⟨n,clock,ret⟩:=FileCall.executed D o V r _ _ _ t u _ _ left right
  have small:B*((mid a).length+1)^b≤Q (src a).length:=
    Nat.mul_le_mul_left B (Nat.pow_le_pow_left (Nat.add_le_add_right (short a) 1) b)
  have time_:u≤gas a*Q (src a).length:=hu.trans (Nat.mul_le_mul_left _ small)
  have bounds:=Nat.mul_le_mul_left (gas a) (pay (src a).length)
  have pp:=pos a
  refine ⟨n,?_,space_mono ret ?_⟩
  · change t≤gas a*P (src a).length at ht
    rw [Nat.mul_add,Nat.mul_add,Nat.mul_one] at bounds
    omega
  · exact (max_le (Nat.le_add_right _ _) (small.trans (Nat.le_add_left _ _))).trans
      ((show P (src a).length+Q (src a).length≤P (src a).length+1+Q (src a).length by omega).trans (pay _))

end Paper7.DensePacketRing.Timed
#print axioms Paper7.DensePacketRing.Timed.sequence
