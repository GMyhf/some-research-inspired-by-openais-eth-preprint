import Paper7.FinitePrecisionMeshWindow
import Paper7.FinitePrecisionMarkedGraph

/-! A true zero-mode child reduces to its old column assignments and
the uniquely routed old row assignments. Both adjacent-window cases
follow from the calculated matrix, with no hypothesis on the old
vertex entries or any other modes. -/

namespace Paper7.ZeroMode

open FinitePrecision NativePackets NativeTiles NativeCauchy ModeLabels SelectedRows SelectedPacket
  NativePacketSum NativeNetwork MenuRows Finset
open scoped BigOperators

variable {a B d groups n:ℕ} {G:Layout a B} (L:TileMap G d groups)
  {R:Type} [CommRing R] (s:Symbols B groups) (small:d<a) (t:Word (a+1)) (z:R)

def empty (s:Symbols B groups) (d n:ℕ) : Address s d n:=fun _ _=>0

noncomputable def route (g:Fin groups) (x:ColBits L g) : RowBits L g :=
  fun p i=>shifted L t p g i (fun j=>x p j.1 j.2)

theorem zero_packet (p:Fin B) (g:Fin groups) (x:PBits L p g) :
    entry L s small t z (empty s d n) p g x=
      ∏i,if x.1 i then localVal L s t z p g i x.2 else 1-localVal L s t z p g i x.2 := by
  classical
  simp only [entry,sourcePowers,empty,Finsupp.coe_zero,Pi.zero_apply,pow_zero,ite_self,prod_const_one,mul_one]
  rw [←MvPolynomial.constantCoeff_eq]
  simp only [rowPolynomial,map_prod,literal,apply_ite MvPolynomial.constantCoeff,map_sub,map_one,affine,
    map_add,map_sum,map_mul,MvPolynomial.constantCoeff_C,MvPolynomial.constantCoeff_X,mul_zero,sum_const_zero,add_zero]

def Routing (K:MatrixEntry G R) (t:Word (a+1)) := ∀p i j,K p i j=
  if node (origin a) t=(G.colSlot p j).val-(G.rowSlot p i).val then 1 else 0

theorem zero_value (matrix:Routing (weights G t z) t) (lab:Printed L s) (old:(g:Fin groups)→Bits L g→R) (g:Fin groups) :
    value L s small t z old (empty s d n) g=∑x:ColBits L g,old g (route L t g x,x) := by
  classical
  rw [value,Fintype.sum_prod_type,sum_comm]
  apply sum_congr rfl;intro x _
  rw [sum_eq_single (route L t g x)]
  · have ok (p:Fin B) (i:Fin (L.rows p g)) : localVal L s t z p g i (fun j=>x p j.1 j.2)=bitR R (route L t g x p i) :=
      physical_routing L s t z matrix lab p g i _
    simp_rw [zero_packet]
    have e : (∏p,∏i,if route L t g x p i then localVal L s t z p g i (fun j=>x p j.1 j.2)
        else 1-localVal L s t z p g i (fun j=>x p j.1 j.2))=1:=by
      apply prod_eq_one;intro p _;apply prod_eq_one;intro i _
      rw [ok];cases route L t g x p i <;> simp [bitR]
    change old g _*(∏p,∏i,if route L t g x p i then localVal L s t z p g i (fun j=>x p j.1 j.2)
        else 1-localVal L s t z p g i (fun j=>x p j.1 j.2))=_
    rw [e,mul_one]
  · intro y _ different
    obtain ⟨p,i,off⟩:∃p i,y p i≠route L t g x p i:=by
      by_contra! same;exact different (funext (fun p=>funext (same p)))
    have v:=physical_routing L s t z matrix lab p g i (fun j=>x p j.1 j.2)
    change localVal L s t z p g i (fun j=>x p j.1 j.2)=bitR R (route L t g x p i) at v
    have fail : (∏q,entry L s small t z (empty s d n) q g (packetBits L g (y,x) q))=0:=by
      apply prod_eq_zero (mem_univ p);rw [zero_packet];apply prod_eq_zero (mem_univ i)
      change (if y p i then localVal L s t z p g i (fun j=>x p j.1 j.2) else 1-localVal L s t z p g i (fun j=>x p j.1 j.2))=0
      rw [v];cases e:y p i <;> cases f:route L t g x p i <;> simp_all [bitR]
    rw [fail,mul_zero]
  · simp

variable {N:Net R} (F:Packing N a B) (O:Ownership F d groups)

theorem actual_child (matrix:Routing (weights F.P t z) t) (lab:Printed O.tiles s) (g:Fin groups) :
    contraction (SelectedRecurrence.childNet s small t z F O (empty s d n) g)=
      ∑x:ColBits O.tiles g,retainedRow F O g (route O.tiles t g x)*retainedCol F O g x := by
  rw [SelectedRecurrence.child_value,zero_value O.tiles s small t z matrix lab];rfl

theorem parity_child (two:(2:R)=0) (lab:Printed O.tiles s) (g:Fin groups) :
    contraction (SelectedRecurrence.childNet s small t z F O (empty s d n) g)=
      ∑x:ColBits O.tiles g,retainedRow F O g (route O.tiles t g x)*retainedCol F O g x :=
  actual_child s small t z F O (MenuParity.entry_of_two two F.P t z) lab g

theorem window_child (ha:0<a) (hp:(2:R)^(a+1)=0) (φ:TruncatedProbeMenu.Base→+*R) (lab:Printed O.tiles s) (g:Fin groups) :
    contraction (SelectedRecurrence.childNet s small (origin a+1) 0 F O (empty s d n) g)=
      ∑x:ColBits O.tiles g,retainedRow F O g (route O.tiles (origin a+1) g x)*retainedCol F O g x := by
  apply actual_child s small _ _ F O _ lab
  intro p i j;rw [MeshRatio.plus_matrix φ ha hp,MeshRatio.plus_node ha]
  by_cases h:(F.P.colSlot p j).val=(F.P.rowSlot p i).val+1
  · rw [if_pos h,if_pos (by omega)]
  · rw [if_neg h,if_neg (by omega)]

#print axioms parity_child
#print axioms window_child

end Paper7.ZeroMode
