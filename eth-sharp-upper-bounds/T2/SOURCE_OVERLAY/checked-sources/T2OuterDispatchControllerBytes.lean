import T2OuterDispatchGreedyWhole02
import CanonicalLength

set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
namespace SharpETH.GeneralSender.ClauseBank
open Paper7 NativeDfsControl Files
open NativeDfsLeaf.MaskFile (size)
open ETHSharpOuter.BinaryCodeParams ETHSharpOuter.BinaryCode
open ETHSharpOuter.PhysicalGreedy ETHSharpOuter.PhysicalGreedy.Rounds

private theorem plen (a b : Word) : (pair a b).length=2*a.length+1+b.length :=
  SharpUpper.Canonical.pair_length _ _

private theorem rank_serial_length {A : Type} (f : A → Word) (xs : List A) (L : Nat)
    (h : ∀ a∈xs,(f a).length=L) :
    (serialInput f xs).length=xs.length*(2*L+1) := by
  induction xs with
  | nil => simp [serialInput]
  | cons a xs ih =>
    unfold serialInput
    rw [List.map_cons,rowBank_cons,plen]
    have rest := ih (fun x m=>h x (List.mem_cons_of_mem _ m))
    unfold serialInput at rest
    rw [h a (List.mem_cons_self ..),rest,List.length_cons]
    ring

def basisPayloadBound {k : Nat} (s : GreedyPlan k) : Nat :=
  2*s.B+1+totalRows s.table.clauses.length s.B*(2*(s.table.clauses.length*(2*(s.table.w+1)+1))+1)

theorem actual_state_basis_length {k : Nat} (s : GreedyPlan k) (j : Nat) :
    (s.cs j).basis.length=basisPayloadBound s := by
  let u := s.measured j 0 s.limitPos
  let bs := s.basisFrames u rfl rfl
  have rs : bs.length = totalRows s.table.clauses.length s.B := by
    change (selectedFrameData u s.Bpos s.rowOrder).length = _
    simp only [selectedFrameData,BankContext.basisFrames,List.length_map,List.length_ofFn]
    unfold totalRows basisOneSide
    ring
  have dl : ∀ ds∈bs,ds.length=s.table.clauses.length := by
    intro ds hm
    change ds∈u.table.basisFrames u.cap (List.ofFn _) at hm
    unfold BankContext.basisFrames at hm
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp hm
    exact List.length_ofFn
  have m : ∀ ds∈bs,(u.table.rankWord ds).length =
      s.table.clauses.length*(2*(s.table.w+1)+1) := by
    intro ds hd
    change (serialInput u.table.code ds).length=_
    have q := rank_serial_length u.table.code ds (s.table.w+1)
      (fun d _=>show (u.table.code d).length=s.table.w+1 from size _ _)
    rw [q,dl ds hd]
  change (pair (tally s.B) (serialInput u.table.rankWord bs)).length=_
  rw [plen,rank_serial_length _ _ _ m,rs]
  simp [basisPayloadBound,tally]

def canonicalByteBound (k n m : Nat) : Nat := n+2+4*m+k*m*(8*n+4)

theorem actual_state_source_bound {k : Nat} (s : GreedyPlan k) :
    s.source.length≤canonicalByteBound k s.table.n s.table.clauses.length := by
  let rows := s.table.clauses.map (List.map Subtype.val)
  have hw : ∀ r∈rows,r.length≤k := by
    intro r hr
    obtain ⟨R,h,rfl⟩ := List.mem_map.mp hr
    rw [List.length_map]
    exact s.table.bound R h
  have hc : ∀ r∈rows,∀ c∈r,c<2*s.table.n := by
    intro r hr c h
    obtain ⟨R,_,rfl⟩ := List.mem_map.mp hr
    obtain ⟨d,_,rfl⟩ := List.mem_map.mp h
    have p := d.property
    omega
  have q := (SharpUpper.Canonical.source_length_bounds s.table.n k rows hw hc).2
  simpa only [rows,List.length_map,canonicalByteBound,GreedyPlan.source] using q

def stateByteBound {k : Nat} (s : GreedyPlan k) : Nat :=
  let n := s.table.n
  let rw := s.table.w+1
  let cw := n+1
  let Q := canonicalByteBound k n s.table.clauses.length
  let B := basisPayloadBound s
  6*n+8*rw+4*cw+4*Q+2*B+12+(3*n)*(2*rw+1)

def controllerByteBound {k : Nat} (s : GreedyPlan k) : Nat :=
  stateByteBound s+6*(s.table.w+1)+2*(s.table.n+1)+4+(s.table.n+1)

theorem actual_state_byte_bound {k : Nat} (s : GreedyPlan k) (j : Nat) (hj : j≤3*s.table.n) :
    (s.cs j).encode.length≤stateByteBound s := by
  let u := s.measured j 0 s.limitPos
  let b := basisPayload u (s.basisFrames u rfl rfl)
  have x := retained_frame_size s.table.n (s.table.w+1) (s.table.n+1)
    s.limit s.top s.source b s.score j hj
  have hh : b.length=basisPayloadBound s := actual_state_basis_length s j
  have src := actual_state_source_bound s
  change (s.cs j).encode.length≤_ at x
  rw [hh] at x
  dsimp [stateByteBound]
  omega

private theorem body_le_encoded (a : Frame) : a.body.length≤a.encode.length := by
  simp only [Frame.body,Frame.encode,Frame.stable,plen]
  omega

/-- Sizes of the actual physical traversal records, not their cardinality. -/
theorem actual_controller_byte_bounds {k : Nat} (s : GreedyPlan k) :
    s.table.n≤controllerByteBound s ∧
    (∀ j≤3*s.table.n,(s.cs j).encode.length≤controllerByteBound s) ∧
    (∀ j<3*s.table.n,∀ i : Nat,
      (render (s.table.w+1) (s.table.n+1) s.limit (s.cs j).body (s.score j) s.top i).encode.length≤
      controllerByteBound s) := by
  refine ⟨?_,?_,?_⟩
  · unfold controllerByteBound
    omega
  · intro j hj
    have h := actual_state_byte_bound s j hj
    unfold controllerByteBound
    omega
  · intro j hj i
    have h := (body_le_encoded (s.cs j)).trans (actual_state_byte_bound s j hj.le)
    rw [render_length]
    unfold controllerByteBound
    omega

#print axioms actual_state_basis_length
#print axioms actual_state_source_bound
#print axioms actual_state_byte_bound
#print axioms actual_controller_byte_bounds
end SharpETH.GeneralSender.ClauseBank