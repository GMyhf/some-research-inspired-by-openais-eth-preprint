import Paper7.FinitePrecisionCreationLocal
import Paper7.FinitePrecisionProgressionWeights
import Paper7.FinitePrecisionControlledInteger

/-! Residue cells of the original single atomic creation-table input.
The progression representation keeps the original integer coordinate,
including its spacing; the normalized coordinate is used only in proofs. -/

namespace Paper7.CreationPrice

open FinitePrecision CanonicalLift CorrelatedDegree TruncatedProbeMenu MvPolynomial
open scoped Classical BigOperators
noncomputable section

def atomic (t : ℕ) : Unit→UnaryBox (q t)→ℤ := fun _ x=>(x ()).val

theorem chart_raw (t c r n : ℕ)
    (fits : Fits (fun _ : Unit=>q t) c (fun _=>r) (fun _=>n))
    (z : UnaryBox (n+1)) :
    (fun i=>atomic t i (cellPoint c (fun _=>r) (fun _=>n) fits z))=
      (fun _ : Unit=>(r:ℤ)+(2:ℤ)^c*(z ()).val) := by
  funext i
  cases i
  simp only [atomic,cellPoint,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]

theorem chart_represented (t b c : ℕ) (j : Fin (q t)) (r n : ℕ)
    (fits : Fits (fun _ : Unit=>q t) c (fun _=>r) (fun _=>n)) :
    ProgressionNewton.Represented (r:ℤ) ((2:ℤ)^c) (n+1) (creation t b+1)
      (fun z=>table t b j (cellPoint c (fun _=>r) (fun _=>n) fits z)) ↔
    ProgressionNewton.Represented (r:ℤ) ((2:ℤ)^c) (n+1) (creation t b+1)
      (fun z=>(2:ℤ)^creation t b*wrap t j (cellPoint c (fun _=>r) (fun _=>n) fits z)) := by
  have eq : (fun z : UnaryBox (n+1)=>table t b j (cellPoint c (fun _=>r) (fun _=>n) fits z))=
      (fun z : UnaryBox (n+1)=>-((2:ℤ)^creation t b*wrap t j (cellPoint c (fun _=>r) (fun _=>n) fits z))+
        eval (fun _=>(r:ℤ)+(2:ℤ)^c*(z ()).val) (affine t b j)) := by
    funext z
    rw [decomposition]
    have raw := chart_raw t c r n fits z
    have same : (fun i=>((cellPoint c (fun _=>r) (fun _=>n) fits z i).val : ℤ))=
        (fun _ : Unit=>(r:ℤ)+(2:ℤ)^c*(z ()).val) := by
      funext i;cases i;exact congrFun raw ()
    rw [same]
    ring
  rw [eq,ProgressionNewton.translate,ProgressionNewton.neg]

theorem chart_residue (t c r n : ℕ)
    (fits : Fits (fun _ : Unit=>q t) c (fun _=>r) (fun _=>n))
    (z : UnaryBox (n+1)) (i : Unit) :
    reduce c (atomic t i (cellPoint c (fun _=>r) (fun _=>n) fits z) : Base)=(r:Word c) := by
  rw [map_intCast]
  change (((r+2^c*(z ()).val : ℕ):ℤ):Word c)=(r:Word c)
  rw [Int.cast_natCast,Nat.cast_add,Nat.cast_mul]
  change (r:ZMod (2^c))+(2^c:ℕ)*(z ()).val=(r:ZMod (2^c))
  rw [ZMod.natCast_self,zero_mul,add_zero]

theorem guarded_represented (t c w : ℕ) (f : UnaryBox (q t)→ℤ)
    (hf : Guarded (fun i x=>(atomic t i x : Base)) c (fun _=>True) w (fun x=>(f x:Word w)))
    (r n : ℕ) (fits : Fits (fun _ : Unit=>q t) c (fun _=>r) (fun _=>n)) :
    ProgressionNewton.Represented (r:ℤ) ((2:ℤ)^c) (n+1) w
      (fun z=>f (cellPoint c (fun _=>r) (fun _=>n) fits z)) := by
  obtain ⟨Q,hQ⟩:=hf.cellwise (fun _=>(r:Word c))
  obtain ⟨P,hP⟩:=integer_lift w Q
  refine ⟨P,fun z=>?_⟩
  have equal := hQ (cellPoint c (fun _=>r) (fun _=>n) fits z) True.intro
    (chart_residue t c r n fits z)
  have raw := chart_raw t c r n fits z
  have lift := hP (fun i=>atomic t i (cellPoint c (fun _=>r) (fun _=>n) fits z))
  rw [lift,raw] at equal
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using (ZMod.intCast_eq_intCast_iff _ _ (2^w)).mp equal

theorem observation_lower (t b c : ℕ) (positive : 1≤t) (depth : c≤t)
    (hf : Guarded (fun i x=>(atomic t i x : Base)) c (fun _=>True) (creation t b+1)
      (fun x=>(table t b (columnOne t positive) x : Word (creation t b+1)))) :
    ProgressionNewton.cost c (2^(t-c)-1)≤creation t b := by
  have represented := guarded_represented t c (creation t b+1) (table t b (columnOne t positive))
    hf (2^c-1) (2^(t-c)-1) (last_cell t c depth)
  rw [chart_represented] at represented
  have same : (fun z : UnaryBox (2^(t-c)-1+1)=>(2:ℤ)^creation t b*wrap t (columnOne t positive)
      (cellPoint c (fun _=>2^c-1) (fun _=>2^(t-c)-1) (last_cell t c depth) z))=
      (fun z : UnaryBox (2^(t-c)-1+1)=>(2:ℤ)^creation t b*∏i : Unit,binomial (z i) (Fin.last (2^(t-c)-1))) := by
    funext z
    rw [last_cell_indicator t c positive depth z]
  rw [same] at represented
  exact (ProgressionNewton.endpoint_iff (2^c-1:ℕ) c (2^(t-c)-1) (creation t b)).mp represented

#print axioms chart_represented
#print axioms guarded_represented
#print axioms observation_lower

end
end Paper7.CreationPrice
