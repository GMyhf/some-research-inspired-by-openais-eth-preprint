import Paper7.NativeModeOriginalBudget
import Paper7.NativeMersenneSameSource

/-! The selected nonzero coefficients and the full original budget
menu at exactly the same root. The upper bound counts every admitted
address regardless of its value. -/
noncomputable section
namespace Paper7.NativeMersenne.Scale
open NativeModeCount SelectedPacket NativePacketSum NativePackets SelectedRecurrence
open scoped BigOperators

theorem square_power (x:ℕ) (hx:4≤x):x^2≤2^x:=by
  obtain ⟨v,rfl⟩:=Nat.exists_eq_add_of_le hx
  clear hx
  induction v with
  | zero=>decide
  | succ v ih=>rw [show 4+(v+1)=4+v+1 by omega,pow_succ 2 (4+v)]
               nlinarith only [ih,Nat.zero_le v,Nat.zero_le (v^2)]

theorem width_ceiling (s p c:ℕ) (start:p≤c*edges s):
    width s p*u s≤(c+40)*edges s*side s:=by
  have pos:0<u s:=by unfold u sq;positivity
  have gr:=growth s
  have a4:4≤a s:=by unfold a u;nlinarith [Nat.mul_le_mul_right (sq s) (show 16≤sq s by omega)]
  have uK:u s*(a s+1)≤side s:=by
    apply LE.le.trans _ (square_power (a s) a4);unfold a;nlinarith
  have u_le:u s≤side s:=by
    have p:=Nat.mul_le_mul_left (u s) (show 1≤a s+1 by omega);omega
  have side_le:side s≤edges s:=by
    unfold side edges;apply Nat.pow_le_pow_right (by decide:1≤2)
    change 2*u s≤131072*u s;omega
  have hu:height s*u s≤4*edges s:=by
    have p:=Nat.div_mul_le_self (3*edges s+u s-1) (u s)
    unfold height;omega
  have partA:=Nat.mul_le_mul_right (u s) start
  have partB:=Nat.mul_le_mul_left (c*edges s) u_le
  have partC:=Nat.mul_le_mul_right (8*side s) hu
  have partD:=Nat.mul_le_mul_left (8*edges s) uK
  unfold width;nlinarith only [partA,partB,partC,partD]

attribute [local instance] tableType

abbrev rootMenu (s p:ℕ):=PrintedMenu (symbols s) 0 (width s p-1) (wires (fullSheet (a s) (allPackets s)).layout)

def listed (s p:ℕ) (β:typedTable s):rootMenu s p:=
  ⟨actualChoice (a s) (pos_a s) (side_room s) (symbols s) (printed_width s p).1 β,
   (admitted s p β).2.2,by
     have e:width s p-1+1=width s p:=by have z:0<width s p:=(printed_width s p).2;omega
     rw [e];exact (admitted s p β).2.1⟩

theorem optimized (B p S K M c:ℕ) (sp:0<S) (kp:0<K) (geo:B*K=M) (width_:p*S^2≤(c+40)*M*K):
    ((S:ℝ)/K)*p+2*((B*2:ℕ):ℝ)/((S:ℝ)/K)≤((c:ℝ)+44)*M/S:=by
  have ps:(0:ℝ)<S:=by exact_mod_cast sp
  have pk:(0:ℝ)<K:=by exact_mod_cast kp
  have eq_:(B:ℝ)*K=M:=by exact_mod_cast geo
  have bound:(p:ℝ)*(S:ℝ)^2≤((c:ℝ)+40)*M*K:=by exact_mod_cast width_
  have first_:((S:ℝ)/K)*p≤((c:ℝ)+40)*M/S:=by
    field_simp [ps.ne',pk.ne'];nlinarith only [bound]
  have second:2*((B*2:ℕ):ℝ)/((S:ℝ)/K)=4*M/S:=by
    push_cast;field_simp [ps.ne',pk.ne'];nlinarith only [eq_]
  rw [second];calc
    _≤((c:ℝ)+40)*M/S+4*M/S:=add_le_add_right first_ _
    _=_:=by ring

theorem complete_budget (s p c:ℕ) (start:p≤c*edges s):
    2^(edges s/(132*sq s))≤Fintype.card (rootMenu s p) ∧
    (Fintype.card (rootMenu s p):ℝ)≤Real.exp (((c:ℝ)+44)*edges s/sq s):=by
  have lower:Function.Injective (listed s p):=by
    intro a b eq_;exact unique_choice _ (pos_a s) (side_room s) _ _ (congrArg Subtype.val eq_)
  refine ⟨(original_table s p).2.2.2.1.trans (Fintype.card_le_of_injective _ lower),?_⟩
  have sp:0<sq s:=Nat.two_pow_pos _
  have kp:0<side s:=Nat.two_pow_pos _
  have pp:(0:ℝ)<(sq s:ℝ)/side s:=div_pos (Nat.cast_pos.mpr sp) (Nat.cast_pos.mpr kp)
  apply (original_count ((sq s:ℝ)/side s) pp (symbols s) 0 (width s p-1) (wires (fullSheet (a s) (allPackets s)).layout)).trans
  apply Real.exp_le_exp.mpr
  exact optimized _ _ _ _ _ _ sp kp (counts s).2
    ((Nat.mul_le_mul_right ((sq s)^2) (Nat.sub_le (width s p) 1)).trans (width_ceiling s p c start))

end Paper7.NativeMersenne.Scale
#print axioms Paper7.NativeMersenne.Scale.complete_budget
