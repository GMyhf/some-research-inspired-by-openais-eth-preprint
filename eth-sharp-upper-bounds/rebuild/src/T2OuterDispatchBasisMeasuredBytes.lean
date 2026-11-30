import T2OuterDispatchBasisBytes
import T2OuterDispatchBasisChargeEnvelope

set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace SharpETH.GeneralSender.ClauseBank
open Paper7 NativeDfsControl Files CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open ETHSharpOuter.PhysicalGreedy
open ETHSharpOuter.BinaryCodeParams ETHSharpOuter.BinaryLocal
open NativeDfsLeaf.MaskFile (mask size)
open SharpUpper.Canonical (pair_length)

def t2TannerFileSize (L M B : Nat) : Nat := 8192*(L+M+B+1)^3

/-- Size estimates derive from the actual packed digit widths. Neither
the selected rank nor the exponential limit is stored in unary. -/
theorem t2_tanner_dimension_upper (k : Nat) (s : TannerLeaf) (L M B : Nat)
    (src : (leafWire s).length≤L) (hm : s.m≤M) (hb : s.B k≤B) :
    let z := L+M+B+1
    (leafWire s).length≤z ∧ dimension s.m (s.B k)≤z ∧ degree s.m (s.B k)≤z ∧
    localRows s.m (s.B k)≤z ∧
    localCut (degree s.m (s.B k)) (s.B k) (logSize s.m)≤z ∧
    gapDenom s.m (s.B k)≤200*z^2 := by
  intro z
  have logcap : logSize s.m≤M+1 := Nat.add_le_add_right ((Nat.log_le_self 2 _).trans hm) 1
  have dcap : degree s.m (s.B k)≤M := (degree_le _ _).trans hm
  have posB : 0<s.B k := by unfold TannerLeaf.B certifiedB occurrenceCap; positivity
  have wd : dimension s.m (s.B k) ≤ M+1 :=
    ((dimension_lt_logSize (m:=s.m) (B:=s.B k) s.property.2 posB).le).trans logcap
  have lr : localRows s.m (s.B k)≤M+1 := by
    unfold localRows localCount
    have d := Nat.div_le_self (degree s.m (s.B k)-1) (8*s.B k)
    omega
  have lc : localCut (degree s.m (s.B k)) (s.B k) (logSize s.m)≤M+1 := by
    unfold localCut
    have d := Nat.div_le_self (degree s.m (s.B k)-1) (localDenom (s.B k) (logSize s.m))
    omega
  have z0 : 0<z := by dsimp [z]; omega
  have a : s.B k≤z := by dsimp [z]; omega
  have b : logSize s.m≤z := by dsimp [z]; omega
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · dsimp [z]; omega
  · dsimp [z]; omega
  · dsimp [z]; omega
  · dsimp [z]; omega
  · dsimp [z]; omega
  · unfold gapDenom
    calc
      _ = 200*(s.B k*logSize s.m) := by ring
      _ ≤ 200*(z*z) := Nat.mul_le_mul_left _ (Nat.mul_le_mul a b)
      _ = _ := by ring

theorem t2_packed_tanner_search_file_envelope (k : Nat) (s : TannerLeaf)
    (L M B : Nat) (src : (leafWire s).length≤L) (hm : s.m≤M) (hb : s.B k≤B) :
    let z := t2TannerFileSize L M B
    let g := actualGraphReference k s
    let l := actualLocalReference k s
    T2TannerFileEnvelope (canonicalGraphSearch k) s g.input g.graphInner.packed z
      ((canonicalGraphSearch k).limit s) g.graphInner.packed.state.limit ∧
    T2TannerFileEnvelope (canonicalLocalSearch k) s l.input l.localInner.packed z
      ((canonicalLocalSearch k).limit s) l.localInner.packed.state.limit := by
  intro Z g l
  obtain ⟨src,dx,dy,lr,lc,gh⟩ := t2_tanner_dimension_upper k s L M B src hm hb
  let z := L+M+B+1
  change gapDenom s.m (s.B k) ≤ 200*z^2 at gh
  have z1 : 1≤z := by dsimp [z]; omega
  have z2 : z≤z^2 := by simpa using (Nat.pow_le_pow_right (by omega : 0<z) (by decide : 1≤2))
  have z3 : z^2≤z^3 := Nat.pow_le_pow_right (by omega) (by decide)
  have gr : degree s.m (s.B k)*dimension s.m (s.B k)≤z^2 := by
    simpa only [pow_two] using Nat.mul_le_mul dy dx
  have lo : localRows s.m (s.B k)*degree s.m (s.B k)≤z^2 := by
    simpa only [pow_two] using Nat.mul_le_mul lr dy
  have md : (tannerMetadata s.m (s.B k)).length≤408*z^2+4 := by
    rw [t2_tanner_meta_bytes]
    omega
  have field : (pair (tannerMetadata s.m (s.B k)) (leafWire s)).length≤840*z^2 := by
    rw [t2_rank_pair_length]
    have h1 : 1≤z^2 := z1.trans z2
    omega
  have gmeta : (canonicalGraphSearch k).dataFields s=graphMeta k s := rfl
  have lmeta : (canonicalLocalSearch k).dataFields s=localMeta k s := rfl
  -- Both reached searches retain the same measured source and metadata.
  -- A single formula supplies the larger of the two bank lengths.
  have bank {α : Type} (F : SearchSource α) (p : α)
      (hW : (F.dataFields p).1≤z^2)
      (hX : (F.dataFields p).2.length≤840*z^2) (j : Nat) :
      (F.state p j).encode.length≤Z := by
    rw [t2_tanner_state_bytes]
    change 6*((F.dataFields p).1+1)+4+(F.dataFields p).2.length+4≤8192*z^3
    have h1 : 1≤z^2 := z1.trans z2
    omega
  have finish {α : Type} (F : SearchSource α) (p : α)
      (hW : (F.dataFields p).1≤z^2)
      (hX : (F.dataFields p).2.length≤840*z^2) :
      (F.endBank p).encode.length≤Z := by
    rw [t2_tanner_end_bytes, ← t2_tanner_state_bytes F p 0]
    exact bank F p hW hX 0
  have inner (r c h : Nat) (hr : r≤z) (hc : c≤z) (hh : h≤200*z^2) :
      2*h+2*r+2*c+3+c*r≤Z ∧
      2*h+1+c*(2*r+1)≤Z ∧
      6*(r+1)+4+(2*h+1+c*(2*r+1))+4≤Z ∧ r+1≤Z := by
    change _ ≤ 8192*z^3 ∧ _ ≤ 8192*z^3 ∧ _ ≤ 8192*z^3 ∧ _ ≤ 8192*z^3
    have prod : c*r≤z^2 := by simpa only [pow_two] using Nat.mul_le_mul hc hr
    have words : c*(2*r+1)=2*(c*r)+c := by ring
    have h1 : 1≤z^2 := z1.trans z2
    omega
  let g0 : Fin ((canonicalGraphSearch k).limit s) := ⟨0,Nat.two_pow_pos _⟩
  let l0 : Fin ((canonicalLocalSearch k).limit s) := ⟨0,Nat.two_pow_pos _⟩
  have gj := inner _ _ _ dx dy gh
  have lj := inner _ _ _ dy lr (lc.trans (z2.trans (by omega)))
  have flat : z^2≤Z := by change z^2≤8192*z^3; omega
  constructor
  · refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,le_rfl,le_rfl⟩
    · rw [t2_tanner_outer_point_bytes]
      change 4*(degree s.m (s.B k)*dimension s.m (s.B k)+1)+(pair (tannerMetadata s.m (s.B k)) (leafWire s)).length+2 ≤8192*z^3
      omega
    · change (canonicalGraphPoint k s g0).graphInner.raw.length≤Z
      rw [canonical_graph_inner_raw_length]; exact gj.1
    · unfold actualInnerWidth
      change 6*(dimension s.m (s.B k)+1)+4+(canonicalGraphPoint k s g0).graphInner.packed.state.body.length+4≤Z
      rw [canonical_graph_inner_body_length]; exact gj.2.2.1
    · change (canonicalGraphPoint k s g0).graphInner.packed.state.body.length≤Z
      rw [canonical_graph_inner_body_length]; exact gj.2.1
    · exact gj.2.2.2
    · change degree s.m (s.B k)*dimension s.m (s.B k)+1≤8192*z^3
      have h1 : 1≤z^2 := z1.trans z2
      omega
    · rw [gmeta]; change (Files.pair (tannerMetadata s.m (s.B k)) (leafWire s)).length≤8192*z^3; omega
    · exact bank _ _ gr field _
    · exact bank _ _ gr field _
    · exact src.trans (z2.trans flat)
    · exact finish _ _ gr field
  · refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,le_rfl,le_rfl⟩
    · rw [t2_tanner_outer_point_bytes]; change 4*(localRows s.m (s.B k)*degree s.m (s.B k)+1)+(pair (tannerMetadata s.m (s.B k)) (leafWire s)).length+2 ≤8192*z^3
      omega
    · change (canonicalLocalPoint k s l0).localInner.raw.length≤Z
      rw [canonical_local_inner_raw_length]; exact lj.1
    · unfold actualInnerWidth
      change 6*(degree s.m (s.B k)+1)+4+(canonicalLocalPoint k s l0).localInner.packed.state.body.length+4≤Z
      rw [canonical_local_inner_body_length]; exact lj.2.2.1
    · change (canonicalLocalPoint k s l0).localInner.packed.state.body.length≤Z
      rw [canonical_local_inner_body_length]; exact lj.2.1
    · exact lj.2.2.2
    · change localRows s.m (s.B k)*degree s.m (s.B k)+1≤8192*z^3
      have h1 : 1≤z^2 := z1.trans z2
      omega
    · rw [lmeta]; change (Files.pair (tannerMetadata s.m (s.B k)) (leafWire s)).length≤8192*z^3; omega
    · exact bank _ _ lo field _
    · exact bank _ _ lo field _
    · exact src.trans (z2.trans flat)
    · exact finish _ _ lo field

#print axioms t2_tanner_dimension_upper
#print axioms t2_packed_tanner_search_file_envelope
end SharpETH.GeneralSender.ClauseBank
