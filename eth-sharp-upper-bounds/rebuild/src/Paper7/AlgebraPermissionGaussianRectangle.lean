import Paper7.AlgebraPermissionGaussianCellExecution
import Paper7.AlgebraPermissionJetProductFile

/-! Iterate real RAM writers in row-major order, with both loop
indices available to the finite printer. The output table retains
every earlier cell and can be read by the following elimination stage. -/
namespace Paper7.PermissionGaussianRectangle
open FinitePrecision NativeBinary WordSimulation.MultiTape Interpreter Flat PermissionJetProductCell

def schedule (n q:ℕ) (block:ℕ→ℕ→List Row):List Row:=
  (List.range n).flatMap fun i=>(List.range q).flatMap (block i)

theorem flat (n q:ℕ) (block:ℕ→ℕ→List Row):
    schedule n q block=(List.range (n*q)).flatMap (fun j=>block (j/q) (j%q)):=by
  rw [←PermissionCompanionPrint.rect n q,List.flatMap_assoc]
  unfold schedule;apply List.flatMap_congr;intro i _
  rw [List.flatMap_map];apply List.flatMap_congr;intro j hj
  have h:=PermissionCoordinateInput.digits i j q (List.mem_range.mp hj);simp [h.1,h.2]

abbrev addr (w d n i j:ℕ):=d+w*(i*n+j)
abbrev holds (w a n q:ℕ) (m:ℤ→Bool) (A:ℕ→ℕ→Word w):Prop:=
  ∀i j,i<n → j<q → view m (addr w a q i j) w=encode w (A i j)

theorem bounded {i j n q:ℕ} (hi:i<n) (hj:j<q) (w a:ℕ):
    addr w a q i j+w≤a+w*(n*q):=after _ _ _ _ (PermissionCoordinateGrid.address_lt _ _ _ _ hi hj)

theorem keep {w a n q d:ℕ} (fit:a+w*(n*q)≤d) (A:ℕ→ℕ→Word w) (m b:ℤ→Bool)
    (old:∀j:ℕ,j<d → b j=m j) (src:holds w a n q m A):holds w a n q b A:=by
  intro i j hi hj;exact (below_view m b d _ w old ((bounded hi hj w a).trans fit)).trans (src i j hi hj)

theorem scan (w d n q:ℕ) (m:ℤ→Bool) (B:ℕ→ℕ→Word w) (block:ℕ→ℕ→List Row)
    (cell:∀i j,i<n → j<q → ∀b:ℤ→Bool,(∀t:ℕ,t<d → b t=m t) →
      let t:=rows 0 b (block i j)
      (∀p:ℕ,p<addr w d q i j → t p=b p) ∧ view t (addr w d q i j) w=encode w (B i j)):
    let ret:=rows 0 m (schedule n q block)
    (∀t:ℕ,t<d → ret t=m t) ∧ holds w d n q ret B:=by
  by_cases z:q=0
  · subst q;rw [flat];simp [rows,holds]
  · have pos:0<q:=by omega
    rw [flat]
    let f (j:ℕ):=block (j/q) (j%q)
    obtain ⟨pres,vals⟩:=PermissionWordOutputs.scan w d (n*q) m f (fun t=>B (t/q) (t%q)) (by
      intro t ht b old
      have eq:t/q*q+t%q=t:=by rw [Nat.mul_comm (t/q) q,Nat.div_add_mod]
      have h:=cell (t/q) (t%q) ((Nat.div_lt_iff_lt_mul pos).mpr ht) (Nat.mod_lt _ pos) b old
      simpa only [addr,eq,f] using h)
    refine ⟨pres,?_⟩;intro i j hi hj
    have val:=vals (i*q+j) (PermissionCoordinateGrid.address_lt _ _ _ _ hi hj)
    obtain ⟨x,y⟩:=PermissionCoordinateInput.digits i j q hj
    simpa only [x,y] using val

#print axioms flat
#print axioms scan
end Paper7.PermissionGaussianRectangle
