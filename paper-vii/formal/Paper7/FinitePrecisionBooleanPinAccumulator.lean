import Paper7.NativeBinaryBitwise
import Paper7.NativeBinaryPaddedCodec
import Paper7.AlgebraMaskBounds
import Paper7.FinitePrecisionAtomicCount

/-! The central evaluator reads the two actual Boolean pin tapes. Each pair
initializes one ripple carry by its AND. The full nonnegative integer count
fits the printed output, without any atomic-word operations. -/
namespace Paper7.FinitePrecision.BooleanPin
open NativeBinary WordSimulation.MultiTape Interpreter Flat
open scoped BigOperators

def base (r w n : ℕ) := 2*r+w*n

def step (r w i : ℕ) : List Row :=
  let d := base r w (i+1)
  let s := d+w
  gate i (r+i) s (· && ·)::rippleRows w (base r w i) (base r w 0) d s

def code (r w : ℕ) : ℕ→List Row
  | 0 => zeroRows w (base r w 0)
  | n+1 => code r w n++step r w n

def total (m : ℤ→Bool) (r n : ℕ) := ∑i∈Finset.range n,BitStream.digit (m i && m (r+i:ℕ))

theorem cost (r w n : ℕ) : (code r w n).length=w+n*(1+5*w) := by
  induction n with
  | zero => simp [code,zeroRows,map_length]
  | succ n ih => simp only [code,List.length_append,ih,step,List.length_cons,ripple_length];ring

theorem state (r w n : ℕ) (hn : n≤r) (m : ℤ→Bool) :
    let v:=rows 0 m (code r w n)
    (∀i : ℕ,i<2*r → v i=m i) ∧ view v (base r w 0) w=BitStream.low w 0 [] ∧
      view v (base r w n) w=BitStream.low w (total m r n) [] := by
  induction n with
  | zero =>
    have z := zero_value w (base r w 0) m
    refine ⟨fun i hi => map_old w _ _ _ _ m i (by simpa [base] using hi),z,?_⟩
    simpa only [total,Finset.range_zero,Finset.sum_empty] using z
  | succ n ih =>
    obtain ⟨pins,zero,prior⟩ := ih (by omega)
    let old := rows 0 m (code r w n)
    let d := base r w (n+1)
    let s := d+w
    let v := writeRow 0 old (gate n (r+n) s (· && ·))
    have step_pos : base r w n+w=d := by dsimp [base,d];ring
    have low : base r w 0+w≤d := by dsimp [base,d];nlinarith
    have unchanged (i : ℕ) (h : i<s) : v i=old i := by
      change writeRow _ _ _ _=_
      rw [gate_value,if_neg (by omega)]
    have carry : v s=(m n && m (r+n:ℕ)) := by
      change writeRow _ _ _ _=_
      rw [gate_value,if_pos rfl]
      dsimp only [old]
      rw [pins n (by omega),pins (r+n) (by omega)]
    have before (i : ℕ) (hi : i<d) : rows 0 v (rippleRows w (base r w n) (base r w 0) d s) i=old i :=
      (ripple_old _ _ _ _ _ _ step_pos.le low le_rfl _ hi).trans (unchanged _ (by dsimp [s];omega))
    simp only [code,rows_append,step]
    have first : 2*r≤d := by dsimp [d,base];omega
    refine ⟨fun i hi => (before i (hi.trans_le first)).trans (pins i hi),
      (below_view old _ d _ w before low).trans zero,?_⟩
    have out := ripple_low w (base r w n) (base r w 0) d s (total m r n) 0 v (m n && m (r+n:ℕ))
      step_pos.le low le_rfl ((below_view old v s _ _ unchanged (by dsimp [s];omega)).trans prior)
        ((below_view old v s _ _ unchanged (by dsimp [s];omega)).trans zero) carry
    simpa only [total,Finset.sum_range_succ,Nat.add_zero] using out

theorem count_is_intersection {r : ℕ} (x y : Finset (Fin r)) (m : ℤ→Bool)
    (left : ∀i : Fin r,m i.val=decide (i∈x)) (right : ∀i : Fin r,m (r+i.val:ℕ)=decide (i∈y)) :
    total m r r=(x∩y).card := by
  classical
  rw [total,←Fin.sum_univ_eq_sum_range]
  calc
    _ = ∑i : Fin r,if i∈x∩y then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      rw [left,right]
      by_cases hx : i∈x <;> by_cases hy : i∈y <;> simp [hx,hy,BitStream.digit]
    _ = _ := by
      rw [←Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]
      simp

def width (r : ℕ) := Nat.clog 2 (r+1)

theorem entire {r : ℕ} (x y : Finset (Fin r)) (m : ℤ→Bool)
    (left : ∀i : Fin r,m i.val=decide (i∈x)) (right : ∀i : Fin r,m (r+i.val:ℕ)=decide (i∈y)) :
    let w:=width r
    let output:=view (rows 0 m (code r w r)) (base r w r) w
    NativeJetBinaryPower.exponent output.reverse=(x∩y).card ∧
      (code r w r).length=w+r*(1+5*w) := by
  have h := (state r (width r) r le_rfl m).2.2
  rw [count_is_intersection x y m left right] at h
  dsimp only
  rw [h,NativeJetBinaryPower.padded_exact]
  · exact ⟨rfl,cost ..⟩
  · have hcap := Nat.le_pow_clog (by decide : 1<2) (r+1)
    have hs := Finset.card_le_univ (x∩y)
    simp only [Fintype.card_fin] at hs
    dsimp only [width];omega

theorem middle (r : ℕ) : 2^r≤(r+1)*r.choose (r/2) := by
  calc
    2^r = ∑i∈Finset.range (r+1),r.choose i := (Nat.sum_range_choose r).symm
    _ ≤ ∑_i∈Finset.range (r+1),r.choose (r/2) := Finset.sum_le_sum (fun i _ => Nat.choose_le_middle i r)
    _ = _ := by simp

end Paper7.FinitePrecision.BooleanPin
#print axioms Paper7.FinitePrecision.BooleanPin.entire
#print axioms Paper7.FinitePrecision.BooleanPin.middle
