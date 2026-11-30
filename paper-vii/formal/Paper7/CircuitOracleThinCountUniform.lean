import Paper7.CircuitOracleThinCountPrices
import Paper7.CircuitOracleThinCountResult

/-! The full binary count has a single original-length clock for the
fixed machine. Its logarithm is eventually below every positive
power, uniformly over the raw oracle table and the input word. -/
namespace Paper7.CircuitLanguages.Relativized.Counter.ThinCount
open ReductionLanguages Filter Scaling

theorem absorbs {w : ℕ→ℕ} (h : Stage.Thin.Hypotheses w) (H : WidthMachine.Computes w) (m : Payload.Program) :
    ∃K,∀ᶠn in atTop,total H m n≤2^(K*(peak w m n+1)) := by
  obtain ⟨P,⟨a,b,poly⟩,upper⟩:=total_bound h H m
  have small:=Gates.Lower.fraction w id PolyBound.identity (Gates.Lower.thin_log h) (Stage.Thin.diverges h 32)
  refine ⟨a+6*b,?_⟩
  filter_upwards [small] with n rn
  let W:=peak w m n
  let E:=2^(4*W)
  have f : 1≤factor m := by unfold factor;omega
  have left : n≤base m n := (Nat.le_add_right n 3).trans (Nat.le_mul_of_pos_left _ f)
  have large : n≤ThinInput.square (base m n) 0 := by
    unfold ThinInput.square ThinInput.base
    rw [pow_two]
    exact (show n≤base m n+0+2 by omega).trans (Nat.le_mul_of_pos_right _ (by omega))
  have le : w n≤W:=h.mono large
  have count : n≤E:=rn.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have pos : 0<E:=Nat.two_pow_pos _
  have num : scale w m n+1≤2^(4*W+2) := by
    change n+E+1≤_
    rw [show 2^(4*W+2)=E*4 from pow_add ..]
    omega
  calc
    total H m n ≤ a*(scale w m n+1)^b := (upper n).trans (poly _)
    _ ≤ 2^a*(2^(4*W+2))^b := Nat.mul_le_mul Nat.lt_two_pow_self.le (Nat.pow_le_pow_left num b)
    _ = 2^(a+(4*W+2)*b) := by rw [pow_add 2 a ((4*W+2)*b),pow_mul 2 (4*W+2) b]
    _ ≤ 2^((a+6*b)*(W+1)) := Nat.pow_le_pow_right (by decide) (by nlinarith)

theorem logarithm {w : ℕ→ℕ} (h : Stage.Thin.Hypotheses w) (m : Payload.Program) (K : ℕ) (ε : ℝ) (pos : 0<ε) :
    ∀ᶠn : ℕ in atTop,(K*(peak w m n+1):ℕ)≤(n:ℝ)^ε := by
  have f : 1≤factor m := by unfold factor;omega
  have diverges : Tendsto (base m) atTop atTop := tendsto_atTop.2 (fun b=>(eventually_ge_atTop b).mono
    (fun n hn=>hn.trans ((Nat.le_add_right n 3).trans (Nat.le_mul_of_pos_left _ f))))
  have small:=diverges.eventually (ThinQuery.subpower h 0 K (ε/2) (by linarith))
  filter_upwards [small,eventually_ge_atTop (2*factor m+4)] with n h small_
  have size : base m n≤n^2 := by
    unfold base
    have a : 2*factor m≤n := by omega
    have b : 3≤n := by omega
    have l:=Nat.mul_le_mul_right n a
    have r:=Nat.mul_le_mul_left (factor m) b
    nlinarith only [l,r]
  have comp:=Real.rpow_le_rpow (Nat.cast_nonneg (base m n)) (show (base m n:ℝ)≤(n:ℝ)^2 by exact_mod_cast size)
    (show 0≤ε/2 by linarith)
  have eq : ((n:ℝ)^2)^(ε/2)=(n:ℝ)^ε := by
    rw [←Real.rpow_natCast,←Real.rpow_mul (Nat.cast_nonneg n)]
    congr 1;norm_num;ring
  exact h.trans (comp.trans_eq eq)

theorem uniform {w : ℕ→ℕ} (h : Stage.Thin.Hypotheses w) (H : WidthMachine.Computes w) (m : Payload.Program) :
    (∀(r : Raw→Bool) (x : Input),
      let A:=(Payload.scheme (Stage.Thin.growth w)).oracle r
      let T:=Payload.clock m x.1
      let v:=m.2.2.1.count A 0 (m.2.2.1.main.initial x) T
      let M:=counter H m
      ∃t≤total H m x.1,let C:=M.execute A 0 (M.initial x) t
        M.command C=.halt ∧ C.head (binaryPort H m)=T+1 ∧
        (∀z b,C.tape (binaryPort H m) z b=RawWriter.sourceCell (Fields.word (CircuitEncoding.Code.field (T+1) v)) z b) ∧
        CircuitEncoding.Code.readNumber (T+1) (List.ofFn (fun i : Fin (T+1)=>C.tape (binaryPort H m) (i.val:ℤ) 0))=some (v,[])) ∧
    ∀ε : ℝ,0<ε → ∀ᶠn : ℕ in atTop,(total H m n:ℝ)≤(2:ℝ)^((n:ℝ)^ε) := by
  refine ⟨complete H m,?_⟩
  obtain ⟨K,upper⟩:=absorbs h H m
  intro ε pos
  filter_upwards [upper,logarithm h m K ε pos] with n cost exponent
  have le:=Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) exponent
  rw [Real.rpow_natCast] at le
  exact le_trans (by exact_mod_cast cost) le

end Paper7.CircuitLanguages.Relativized.Counter.ThinCount
#print axioms Paper7.CircuitLanguages.Relativized.Counter.ThinCount.uniform
