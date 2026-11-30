import Paper7.FinitePrecisionAtomicTrace

/-! Exact public precision resources for one and the same shifted pairing
on the entire independent atomic word domain. -/

namespace Paper7.FinitePrecision.AtomicPins

open ParityCircuit

theorem exact_terminal {r P j} (s:Fin r→ℕ) (k:Fin r) (hP:j<P) (ha:s k≤j)
    (hm:∀i,s k≤s i) :
    IsLeast {a|WordTerminal 1 a (bit (P:=P) s j)} (2^(j-s k)-1) := by
  refine ⟨terminal_upper s j (s k) hm ha,?_⟩
  intro a hg
  have hp:0<P:=by omega
  have h:=restrictTerminal (pinMap hp k) hg
  simp only [pin_bit hp s k j ha] at h
  exact (least_digit_final_shift (2^P) (j-s k) (Nat.pow_lt_pow_right (by decide) (by omega))).2 h

theorem exact_depth {r P j} (s:Fin r→ℕ) (k:Fin r) (hP:j<P) (ha:s k≤j)
    (hm:∀i,s k≤s i) :
    precisionDepth 1 (fun x:Pins r P=>(bit s j x:Word 1))=j-s k := by
  let f:=fun x:Pins r P=>(bit s j x:Word 1)
  let t:=j-s k
  have hp:0<P:=by omega
  apply le_antisymm
  · have h := (staged_iff_depth_le _ _ _).mp (central_staged (P:=P) s j (s k) hm ha)
    simpa [depth_replicate,show Nat.log 2 2=1 by simpa only [pow_one] using Nat.log_pow (by decide:1<2) 1] using h
  · have h:=restrictPath (pinMap hp k) (least_path_weight 1 f).1
    simp only [f,pin_bit hp s k j ha] at h
    exact digit_path_lower (Nat.pow_lt_pow_right (by decide) (by omega)) h

theorem exact_path {r P j} (s:Fin r→ℕ) (k:Fin r) (hP:j<P) (ha:s k≤j)
    (hm:∀i,s k≤s i) :
    IsLeast {u|PathGate (sides r P) u 1 (fun x=>(bit s j x:Word 1))} (j-s k) := by
  rw [←exact_depth s k hP ha hm]
  exact ⟨(least_path_weight 1 _).1,fun _ h=>(least_path_weight 1 _).2 _ h⟩

theorem active_width {r P j d} (s:Fin r→ℕ) (k:Fin r) (hP:j<P) (ha:s k≤j)
    (hm:∀i,s k≤s i) (hd:0<d) :
    let t:=j-s k
    IsLeast {M|1≤M ∧ Limited (sides r P) (activeWidth M) d 1 (fun x=>(bit s j x:Word 1))}
      (1+optimalLoss d (t/d) (t%d)) := by
  have h:=least_active_width hd 1 (fun x:Pins r P=>(bit s j x:Word 1))
  dsimp only at h ⊢
  simpa only [exact_depth s k hP ha hm] using h

theorem inactive {r P j} (s:Fin r→ℕ) (h:∀i,j<s i) (x:Pins r P) : bit s j x=0 := by
  have e:=factor_count s (j+1) h x
  rw [bit,e,Nat.testBit_two_pow_mul]
  simp

theorem inactive_terminal {r P j} (s:Fin r→ℕ) (h:∀i,j<s i) :
    IsLeast {a|WordTerminal 1 a (bit (P:=P) s j)} 0 := by
  refine ⟨⟨_,WordGate.constant _ 0,fun x=>?_⟩,fun a _=>Nat.zero_le a⟩
  simp [inactive s h,publicShift]

theorem inactive_path {r P j} (s:Fin r→ℕ) (h:∀i,j<s i) :
    IsLeast {u|PathGate (sides r P) u 1 (fun x=>(bit s j x:Word 1))} 0 := by
  refine ⟨?_,fun a _=>Nat.zero_le a⟩
  simpa only [inactive s h] using (PathGate.constant (side:=sides r P) 1 0)

#print axioms exact_terminal
#print axioms exact_depth
#print axioms exact_path
#print axioms active_width
#print axioms inactive_terminal
#print axioms inactive_path

end Paper7.FinitePrecision.AtomicPins
