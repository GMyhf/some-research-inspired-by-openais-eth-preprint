import Paper7.FinitePrecisionCreationObservationCells

/-! Exact observation criterion for N10. Sufficiency is an actual
typed program: inspect the low c digits once, select the corresponding
integer polynomial, and evaluate it on the original atomic input. -/

namespace Paper7.CreationPrice

open FinitePrecision CanonicalLift CorrelatedDegree TruncatedProbeMenu MvPolynomial
open scoped Classical
noncomputable section

theorem residue_fits (t c : ℕ) (depth : c≤t) (r : Word c) :
    Fits (fun _ : Unit=>q t) c (fun _=>r.val) (fun _=>2^(t-c)-1) := by
  intro _
  change r.val+2^c*(2^(t-c)-1)<2^t
  have range : r.val<2^c := ZMod.val_lt r
  have size : 2^c*2^(t-c)=2^t := by rw [←pow_add,Nat.add_sub_of_le depth]
  have succ : 2^(t-c)-1+1=2^(t-c) := Nat.sub_add_cancel (Nat.two_pow_pos _)
  nlinarith

theorem residue_exhausts (t c : ℕ) (depth : c≤t) (r : Word c) (x : UnaryBox (q t))
    (same : (atomic t () x:Word c)=r) :
    ∃z : UnaryBox (2^(t-c)-1+1),
      cellPoint c (fun _=>r.val) (fun _=>2^(t-c)-1) (residue_fits t c depth r) z=x := by
  have size : 2^c*2^(t-c)=q t := by rw [←pow_add,Nat.add_sub_of_le depth];rfl
  have positive := Nat.two_pow_pos c
  have residue : (x ()).val%2^c=r.val := by
    simpa only [atomic,Int.cast_natCast,ZMod.val_natCast] using congrArg (fun z : Word c=>z.val) same
  have small : (x ()).val/2^c<2^(t-c) := by
    apply (Nat.div_lt_iff_lt_mul positive).mpr
    rw [mul_comm,size]
    exact (x ()).isLt
  have length : 2^(t-c)-1+1=2^(t-c) := Nat.sub_add_cancel (Nat.two_pow_pos _)
  let z : UnaryBox (2^(t-c)-1+1) := fun _=>⟨(x ()).val/2^c,by
    change (x ()).val/2^c<2^(t-c)-1+1
    omega⟩
  refine ⟨z,?_⟩
  funext i
  cases i
  apply Fin.ext
  change r.val+2^c*((x ()).val/2^c)=(x ()).val
  rw [←residue]
  exact Nat.mod_add_div _ _

theorem residue_polynomial (t b c : ℕ) (depth : c≤t)
    (enough : ProgressionNewton.cost c (2^(t-c)-1)≤creation t b)
    (j : Fin (q t)) (r : Word c) :
    ∃P : MvPolynomial Unit ℤ,∀x : UnaryBox (q t),(atomic t () x:Word c)=r →
      (eval (fun i=>atomic t i x) P : Word (creation t b+1))=(table t b j x : Word (creation t b+1)) := by
  let fits:=residue_fits t c depth r
  have h := ProgressionNewton.represented_scaled (r.val:ℤ) c (2^(t-c)-1+1) (creation t b)
    (fun z=>wrap t j (cellPoint c (fun _=>r.val) (fun _=>2^(t-c)-1) fits z))
    (by simpa only [Nat.add_sub_cancel] using enough)
  have actual := (chart_represented t b c j r.val (2^(t-c)-1) fits).mpr h
  obtain ⟨P,hP⟩:=actual
  refine ⟨P,fun x hx=>?_⟩
  obtain ⟨z,hz⟩:=residue_exhausts t c depth r x hx
  have eq : (eval (fun _=>(r.val:ℤ)+(2:ℤ)^c*(z ()).val) P : Word (creation t b+1))=
      (table t b j (cellPoint c (fun _=>r.val) (fun _=>2^(t-c)-1) fits z) : Word (creation t b+1)) := by
    apply (ZMod.intCast_eq_intCast_iff _ _ (2^(creation t b+1))).mpr
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using hP z
  rw [←chart_raw t c r.val (2^(t-c)-1) fits z,hz] at eq
  exact eq

theorem observation_upper (t b c : ℕ) (depth : c≤t)
    (enough : ProgressionNewton.cost c (2^(t-c)-1)≤creation t b) (j : Fin (q t)) :
    Guarded (fun i x=>(atomic t i x : Base)) c (fun _=>True) (creation t b+1)
      (fun x=>(table t b j x : Word (creation t b+1))) := by
  choose P hP using residue_polynomial t b c depth enough j
  let g : Word c→UnaryBox (q t)→Word (creation t b+1) :=
    fun r x=>(eval (fun i=>atomic t i x) (P r) : Word (creation t b+1))
  have input : Guarded (fun i x=>(atomic t i x : Base)) c (fun _=>True) c
      (fun x=>(atomic t () x:Word c)) := by
    simpa only [map_intCast] using Guarded.input (raw:=fun i x=>(atomic t i x:Base)) (c:=c) (fun _=>True) c ()
  have branch : ∀r : Word c,Guarded (fun i x=>(atomic t i x : Base)) c
      (fun x=>True ∧ (atomic t () x:Word c)=r) (creation t b+1) (g r) :=
    fun r=>Guarded.integer_polynomial (atomic t) c _ _ (P r)
  have program:=input.select le_rfl g branch
  have correct : (fun x=>g (atomic t () x:Word c) x)=
      (fun x=>(table t b j x : Word (creation t b+1))) := funext (fun x=>hP _ x rfl)
  rw [correct] at program
  exact program

theorem observation_upper_controlled (t b c : ℕ) (depth : c≤t)
    (enough : ProgressionNewton.cost c (2^(t-c)-1)≤creation t b) (j : Fin (q t)) :
    Controlled (atomic t) c [] (creation t b+1)
      (fun x=>(table t b j x : Word (creation t b+1))) := by
  choose P hP using residue_polynomial t b c depth enough j
  let g : Word c→UnaryBox (q t)→Word (creation t b+1) :=
    fun r x=>(eval (fun i=>atomic t i x) (P r) : Word (creation t b+1))
  have program:=(Controlled.input (raw:=atomic t) (c:=c) c ()).select le_rfl g
    (fun r=>Controlled.integer_polynomial (atomic t) c _ (P r))
  have correct : (fun x=>g (atomic t () x:Word c) x)=
      (fun x=>(table t b j x : Word (creation t b+1))) := funext (fun x=>hP _ x rfl)
  rw [correct] at program
  exact program

theorem observation_exact (t b c : ℕ) (positive : 1≤t) (depth : c≤t) :
    (∀j : Fin (q t),Guarded (fun i x=>(atomic t i x : Base)) c (fun _=>True) (creation t b+1)
      (fun x=>(table t b j x : Word (creation t b+1)))) ↔
      ProgressionNewton.cost c (2^(t-c)-1)≤creation t b :=
  ⟨fun h=>observation_lower t b c positive depth (h (columnOne t positive)),
    fun h j=>observation_upper t b c depth h j⟩

#print axioms residue_polynomial
#print axioms observation_upper
#print axioms observation_upper_controlled
#print axioms observation_exact

end
end Paper7.CreationPrice
