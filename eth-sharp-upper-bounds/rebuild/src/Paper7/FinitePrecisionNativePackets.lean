import NativeEscape
import Paper7.FinitePrecisionNativeKernel

/-! Packets with arbitrary missing slots. Each address is the actual signed
column-minus-row difference in the printed complete residue grid. -/

namespace Paper7.NativePackets

open FinitePrecision NativeCauchy Polynomial
open scoped BigOperators Polynomial

structure Layout (a B:ℕ) where
  rows : Fin B→ℕ
  cols : Fin B→ℕ
  rowSlot : (k:Fin B)→Fin (rows k)→Fin (2^a)
  colSlot : (k:Fin B)→Fin (cols k)→Fin (2^a)
  row_inj : ∀k,Function.Injective (rowSlot k)
  col_inj : ∀k,Function.Injective (colSlot k)

variable {a B:ℕ} (G:Layout a B) {R S:Type} [CommRing R] [CommRing S]

abbrev Row := (k:Fin B) × Fin (G.rows k)
abbrev Col := (k:Fin B) × Fin (G.cols k)
abbrev Y := (k:Fin B)→Fin (G.rows k)→Bool
abbrev Xbits := (k:Fin B)→Fin (G.cols k)→Bool

def origin (a:ℕ) : Word (a+1) := ((2^a:ℕ):Word (a+1))

def address {k:Fin B} (i:Fin (G.rows k)) (j:Fin (G.cols k)) : Word (a+1) :=
  ((2^a+(G.colSlot k j).val-(G.rowSlot k i).val:ℕ):Word (a+1))

theorem address_gap {k:Fin B} (i:Fin (G.rows k)) (j:Fin (G.cols k)) :
    node (origin a) (address G i j)=(G.colSlot k j).val-(G.rowSlot k i).val := by
  have hr: (G.rowSlot k i).val<2^a:=(G.rowSlot k i).isLt
  have hc: (G.colSlot k j).val<2^a:=(G.colSlot k j).isLt
  have hp:0<2^a:=by positivity
  simp only [node,gap,address,origin,ZMod.val_natCast,pow_succ]
  rw [Nat.mod_eq_of_lt (show 2^a+(G.colSlot k j).val-(G.rowSlot k i).val<2^a*2 by omega),
    Nat.mod_eq_of_lt (show 2^a<2^a*2 by omega)]
  omega

noncomputable def weights (t:Word (a+1)) (z:R) (k:Fin B) (i:Fin (G.rows k)) (j:Fin (G.cols k)) : R :=
  probe R (origin a) t (address G i j) z

abbrev MatrixEntry (R:Type) := (k:Fin B)→Fin (G.rows k)→Fin (G.cols k)→R
abbrev RowUnary (R:Type) := (k:Fin B)→Fin (G.rows k)→Bool→R
abbrev ColUnary (R:Type) := (k:Fin B)→Fin (G.cols k)→Bool→R

def form (K:MatrixEntry G R) (k:Fin B) (x:Fin (G.cols k)→Bool) (i:Fin (G.rows k)) :=
  ∑j,if x j then K k i j else 0

def deformation (A:Y G→R) (C:Xbits G→R) (K:MatrixEntry G R) :=
  ∑x:Xbits G,∑y:Y G,A y*C x*
    ∏k,∏i,if y k i then form G K k (x k) i else 1-form G K k (x k) i

def small (r:RowUnary G R) (c:ColUnary G R) (K:MatrixEntry G R) :=
  ∏k,∑x:Fin (G.cols k)→Bool,(∏j,c k j (x j))*
    ∏i,(r k i false+(r k i true-r k i false)*form G K k x i)

theorem factor_deformation (α β:R) (r:RowUnary G R) (c:ColUnary G R) (K:MatrixEntry G R) :
    deformation G (fun y=>α*∏k,∏i,r k i (y k i)) (fun x=>β*∏k,∏j,c k j (x k j)) K=
      (α*β)*small G r c K := by
  unfold deformation small
  rw [←NativeEscape.packet_deformation r c (form G K),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  simp only [Finset.prod_mul_distrib]
  ring

theorem small_map (φ:R→+*S) (r:RowUnary G R) (c:ColUnary G R) (K:MatrixEntry G R) :
    φ (small G r c K)=small G (fun k i b=>φ (r k i b)) (fun k j b=>φ (c k j b))
      (fun k i j=>φ (K k i j)) := by
  simp only [small,form,map_prod,map_sum,map_mul,map_add,map_sub,apply_ite φ,map_zero]

noncomputable def packetPoly (t:Word (a+1)) (r:RowUnary G R) (c:ColUnary G R) : R[X] :=
  small G (fun k i b=>C (r k i b)) (fun k i b=>C (c k i b))
    (fun _ i j=>localKernel R (origin a) t (address G i j))

theorem packet_eval (t:Word (a+1)) (r:RowUnary G R) (c:ColUnary G R) (z:R) :
    (packetPoly G t r c).eval z=small G r c (weights G t z) := by
  change (evalRingHom z) (small G _ _ _)=_
  simp only [small_map,coe_evalRingHom,eval_C,←probe_eval]
  rfl

def wires := ∑k,G.rows k

theorem packet_degree (t:Word (a+1)) (r:RowUnary G R) (c:ColUnary G R) :
    (packetPoly G t r c).natDegree≤wires G*(2^(a+1)-1) := by
  let d:=2^(a+1)-1
  unfold packetPoly small
  apply (natDegree_prod_le ..).trans
  rw [wires,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro k _
  apply natDegree_sum_le_of_forall_le
  intro x _
  rw [←map_prod]
  apply (natDegree_C_mul_le ..).trans
  apply (natDegree_prod_le ..).trans
  calc
    _≤∑_i:Fin (G.rows k),d := by
      apply Finset.sum_le_sum
      intro i _
      apply (natDegree_add_le ..).trans (max_le (by simp) _)
      rw [←map_sub]
      apply (natDegree_C_mul_le ..).trans
      apply natDegree_sum_le_of_forall_le
      intro j _
      by_cases hx:x j
      · simpa only [hx,if_true] using local_degree (R:=R) (origin a) t (address G i j)
      · simp [hx]
    _=_ := by simp [d]

theorem retained (t:Word (a+1)) (r:RowUnary G R) (c:ColUnary G R) (scale:R)
    (z:Fin (wires G*(2^(a+1)-1)+1)→R) (h:NativeProbes.Separated z) (q:ℕ) :
    NativeProbes.retain z (fun j=>scale*small G r c (weights G t (z j))) q=
      fun k:Fin q=>(C scale*packetPoly G t r c).coeff k := by
  have e (j:Fin (wires G*(2^(a+1)-1)+1)) :
      scale*small G r c (weights G t (z j))=(C scale*packetPoly G t r c).eval (z j) := by
    rw [eval_mul,eval_C,packet_eval]
  simp_rw [e]
  exact NativeProbes.retain_correct z h _ (Nat.lt_succ_of_le ((natDegree_C_mul_le ..).trans (packet_degree G t r c))) q

#print axioms address_gap
#print axioms factor_deformation
#print axioms packet_eval
#print axioms packet_degree
#print axioms retained

end Paper7.NativePackets
