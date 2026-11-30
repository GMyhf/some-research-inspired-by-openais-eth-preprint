import OriginalRankTannerInner06
import ClauseTannerWalshSemantics
import ClauseTannerMeasured
import RankedBinaryLocal

namespace SharpETH.GeneralSender.ClauseBank
open Paper7 NativeDfsControl Files
open NativeDfsLeaf.MaskFile (mask size)
open ETHSharpOuter.BinaryLocal
open SharpETH.GeneralSender.TannerZip.Chunks (Input)

theorem frameBank_concat (xs : List Word) :
    rowBank xs = xs.flatMap (fun x=>pair x []) := rfl

theorem packed_row_order (c d rank : Nat) (fit : rank<2^(c*d)) :
    (List.range c).map (packedRow c d rank) =
      List.ofFn (fun i : Fin c=>List.ofFn (matrixAt c d rank i)) := by
  apply List.ext_getElem
  · simp
  · intro j hl hr
    simp only [List.getElem_map,List.getElem_range,List.getElem_ofFn]
    have bound : j<c := by simpa only [List.length_ofFn] using hr
    exact packed_row_exact c d rank fit ⟨j,bound⟩

def packedInput (c d rank : Nat) : Input :=
  ⟨d,c,mask (c*d) rank,by rw [size]⟩

theorem packed_frame_bank (c d rank : Nat) (fit : rank<2^(c*d)) :
    (packedInput c d rank).out =
      serialInput List.ofFn (List.ofFn (matrixAt c d rank)) := by
  unfold Input.out serialInput
  rw [frameBank_concat]
  have o := packed_row_order c d rank fit
  have map_eq : List.map (fun v : Fin d→Bool=>List.ofFn v) (List.ofFn (matrixAt c d rank)) =
      List.ofFn (fun i : Fin c=>List.ofFn (matrixAt c d rank i)) :=
    (List.ofFn_comp' (matrixAt c d rank) List.ofFn).symm
  rw [map_eq,←o,List.flatMap_map]
  apply congrArg (fun f : Nat→Word=>(List.range c).flatMap f)
  funext j
  simp [packedInput,Input.frameRow,packedRow,Nat.mul_comm]

#print axioms packed_row_order
#print axioms packed_frame_bank
end SharpETH.GeneralSender.ClauseBank






namespace SharpETH.GeneralSender.ClauseBank
open Paper7 NativeDfsControl Files
open NativeDfsLeaf.MaskFile (mask)
open ETHSharpOuter.BinaryLocal
open SharpETH.GeneralSender.TannerBits
open scoped BigOperators

theorem print_tanner_score_of_bit (decode : Bool→Nat) (w : Nat) :
    Prints (fun b : Bool=>[b]) (fun b=>mask w (decode b)) :=
  (substitute (fun b : Bool=>[b]) (fun b=>mask w (decode b))).congr (fun b=>by simp)

theorem listWeight_count {d : Nat} (w : Fin d → Bool) :
    ones (List.ofFn w) = ETHSharpOuter.BinaryLocal.weight w := by
  have count : ∀ {d : Nat} (w : Fin d → Bool),
      ones (List.ofFn w) = ∑ i, if w i then 1 else 0 := by
    intro d
    induction d with
    | zero => intro w; simp [ones]
    | succ d ih =>
      intro w
      rw [List.ofFn_succ,Fin.sum_univ_succ]
      have e := ih (fun i=>w i.succ)
      cases w 0 <;> simp [ones] at e ⊢ <;> omega
  rw [count,weight,Finset.card_filter]

structure LocalCol where
  c : Nat
  d : Nat
  cutoff : Nat
  candidate : Nat
  point : Nat
  room : point < 2^d
  bound : List Bool

def LocalCol.retained (s : LocalCol) : RetainedTest :=
  ⟨⟨s.d,s.point,s.room⟩,s.cutoff,List.ofFn (matrixAt s.c s.d s.candidate),s.bound⟩

def LocalCol.bad (s : LocalCol) : Bool :=
  badAt s.c s.d s.cutoff (matrixAt s.c s.d s.candidate) s.point

/-- The physical point score is the original exact local test, serialized
on its two-bit callback ABI, not a rounded or independently reweighted
surrogate. The chosen candidate is the actual retained matrix. -/
theorem actual_local_callback_score :
    Computes (fun s : LocalCol=>s.retained.request)
      (fun s=>mask 2 (if s.bad then 0 else 1)) := by
  have run : Computes (fun s : LocalCol=>s.retained.request) (fun s=>[s.bad]) := by
    apply (actual_inner_local_point.reindex LocalCol.retained).congr
    intro s
    apply congrArg (fun b : Bool=>[b])
    apply decide_eq_decide.mpr
    change (0<ones (List.ofFn (wordAt s.d s.point)) ∧
      ones (List.ofFn (wordAt s.d s.point))<s.cutoff ∧
      ∀ a∈List.ofFn (matrixAt s.c s.d s.candidate),
        passes (wordAt s.d s.point) a) ↔ _
    simp [listWeight_count]
  exact run.then_ ((print_tanner_score_of_bit (fun b=>if b then 0 else 1) 2).reindex LocalCol.bad).computes

#print axioms listWeight_count
#print axioms actual_local_callback_score
end SharpETH.GeneralSender.ClauseBank




namespace SharpETH.GeneralSender.ClauseBank
open Paper7 NativeDfsControl Files
open NativeDfsLeaf.MaskFile (mask)
open ETHSharpOuter.BinaryLocal ETHSharpOuter.BinaryWalsh
open SharpETH.GeneralSender.TannerBits
open scoped BigOperators

structure GraphCol where
  degree : Nat
  width : Nat
  q : Nat
  candidate : Nat
  point : Nat
  room : point < 2^width
  bound : List Bool

def GraphCol.retained (s : GraphCol) : RetainedTest :=
  ⟨⟨s.width,s.point,s.room⟩,s.q,List.ofFn (matrixAt s.degree s.width s.candidate),s.bound⟩

def GraphCol.data (s : GraphCol) : GraphPoint :=
  ⟨s.q, physicalWord s.retained.a,s.retained.bank⟩

def GraphCol.bad (s : GraphCol) : Bool :=
  badCharacter s.width s.degree s.q s.candidate s.point

private theorem odd_as_ofFn (s : GraphCol) :
    oddPorts s.data =
      List.ofFn (fun i : Fin s.degree=>decide
        (¬passes (wordAt s.width s.point) (matrixAt s.degree s.width s.candidate i))) := by
  have parity_neg (u : Fin s.width→Bool) (r : Fin s.width→Bool) :
      (!decide (passes u r))=decide (¬passes u r) := by
    by_cases h:passes u r <;> simp [h]
  let Q := matrixAt s.degree s.width s.candidate
  let w := wordAt s.width s.point
  change List.map (fun b=>!b) ((List.ofFn Q).flatMap (fun r=>[decide (passes w r)])) = _
  rw [←List.map_eq_flatMap,List.map_map]
  rw [List.map_ofFn]
  apply congrArg List.ofFn
  funext i
  exact parity_neg w (Q i)

theorem graph_pass_exact (s : GraphCol) : passGraphPoint s.data ↔ s.bad=false := by
  let w := wordAt s.width s.point
  let Q := matrixAt s.degree s.width s.candidate
  have wt : ones (oddPorts s.data)=oddCount w Q := by
    rw [odd_as_ofFn,listWeight_count,weight,Finset.card_filter]
    unfold oddCount
    congr 1
    funext i
    by_cases h:passes w (Q i) <;> simp [h,w,Q]
  have length_ : (oddPorts s.data).length=s.degree := by rw [odd_as_ofFn,List.length_ofFn]
  have walsh :
      walshGap (s.q,oddPorts s.data) =
        (ETHSharpOuter.ETHSharpWalsh.WalshExistence.walshInt
          (shiftAt s.width s.degree s.candidate) (characterAt s.width s.point)).natAbs := by
    rw [integer_gap]
    change ((↑(oddPorts s.data).length : Int)-2*(ones (oddPorts s.data):Int)).natAbs=_
    rw [length_,wt]
    exact congrArg Int.natAbs (literal_walsh_sum w Q).symm
  have zero : ones s.data.character.raw=0 ↔ characterAt s.width s.point=0 := by
    change ones (List.ofFn w)=0 ↔ _
    rw [listWeight_count,weight,Finset.card_eq_zero]
    rw [Finset.eq_empty_iff_forall_notMem]
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Bool.not_eq_true]
    constructor
    · intro h
      funext i
      change bitF2 (w i)=0
      rw [h i]
      decide
    · intro h i
      have hi : bitF2 (w i)=0 := congrFun h i
      cases z:w i
      · rfl
      · simp [z,bitF2] at hi
  let A := characterAt s.width s.point
  let z := ETHSharpOuter.ETHSharpWalsh.WalshExistence.walshInt
    (shiftAt s.width s.degree s.candidate) A
  have cmp : s.q*z.natAbs≤s.degree ↔ (s.q:Int)*|z|≤s.degree := by
    rw [Int.abs_eq_natAbs,←Int.natCast_mul,Int.ofNat_le]
  change (ones s.data.character.raw=0 ∨ s.q*walshGap (s.q,oddPorts s.data)≤(oddPorts s.data).length) ↔
    decide (A≠0 ∧ (s.degree:Int)<(s.q:Int)*|z|)=false
  rw [zero,walsh,length_,cmp]
  by_cases h:A=0 <;> simp [h,A]

/-- Machine point callback for the exact full signed Walsh character test
on the physical chosen candidate table and current character rank. -/
theorem actual_graph_callback_score :
    Computes (fun s : GraphCol=>s.retained.request)
      (fun s=>mask 2 (if s.bad then 0 else 1)) := by
  have run : Computes (fun s : GraphCol=>s.retained.request) (fun s=>[!s.bad]) := by
    apply (actual_inner_graph_point.reindex GraphCol.retained).congr
    intro s
    have h := graph_pass_exact s
    cases b:s.bad <;> simp [b] at h ⊢ <;> simpa [GraphCol.data] using h
  have bit := print_tanner_score_of_bit (fun b=>if b then 1 else 0) 2
  apply (run.then_ ((bit.reindex (fun s : GraphCol=>!s.bad)).computes)).congr
  intro s
  cases h:s.bad <;> simp [h]

#print axioms graph_pass_exact
#print axioms actual_graph_callback_score
end SharpETH.GeneralSender.ClauseBank




namespace SharpETH.GeneralSender.ClauseBank
open Paper7 NativeDfsControl Files
open NativeDfsLeaf.MaskFile (mask size)
open ETHSharpOuter.BinaryCodeParams ETHSharpOuter.BinaryLocal
open SharpETH.GeneralSender.TannerZip.Chunks (Input)

structure OuterPoint (k : Nat) (isLocal : Bool) where
  leaf : TannerLeaf
  n : Nat
  fit : n<2^(if isLocal then (localMeta k leaf).1 else (graphMeta k leaf).1)

def OuterPoint.meta_ {k isLocal} (s : OuterPoint k isLocal) :=
  if isLocal then localMeta k s.leaf else graphMeta k s.leaf

def OuterPoint.chosen {k isLocal} (s : OuterPoint k isLocal) : FinishedRank :=
  ⟨s.meta_.1,s.n,by cases isLocal <;> exact s.fit⟩

def OuterPoint.input {k isLocal} (s : OuterPoint k isLocal) :=
  pair s.chosen.src (pair (mask (s.meta_.1+1) (2^s.meta_.1)) s.meta_.2)

def OuterPoint.rowWidth {k isLocal} (s : OuterPoint k isLocal) : Nat :=
  if isLocal then degree s.leaf.m (s.leaf.B k) else dimension s.leaf.m (s.leaf.B k)

def OuterPoint.rowCount {k isLocal} (s : OuterPoint k isLocal) : Nat :=
  if isLocal then localRows s.leaf.m (s.leaf.B k) else degree s.leaf.m (s.leaf.B k)

def OuterPoint.threshold {k isLocal} (s : OuterPoint k isLocal) : Nat :=
  if isLocal then localCut (degree s.leaf.m (s.leaf.B k)) (s.leaf.B k) (logSize s.leaf.m)
  else gapDenom s.leaf.m (s.leaf.B k)

def OuterPoint.seed {k isLocal} (s : OuterPoint k isLocal) : InnerSeed :=
  ⟨s.threshold,⟨s.rowWidth,s.rowCount,s.chosen.out,by
    rw [FinishedRank.out, size]
    cases isLocal <;> rfl⟩⟩

/-- Read the physical outer search state, strip its rank guard, and attach
the measured inner width, row count, and test threshold; the matrices are
only the decoded current rank, never a claimed extra input. -/
theorem actual_outer_point_source (k : Nat) (isLocal : Bool) :
    Computes (OuterPoint.input (k:=k) (isLocal:=isLocal)) (fun s=>s.seed.source) := by
  cases isLocal
  · let raw := copy (OuterPoint.input (k:=k) (isLocal:=false))
    have dims : Prints _ (fun s : OuterPoint k false=>tannerMetadata s.leaf.m (s.leaf.B k)) :=
      raw.second.second.first
    have matrix := raw.first.computes.then_ (actual_selected_payload.reindex OuterPoint.chosen)
    exact dims.first.computes.both (dims.second.second.first.computes.both
      (dims.second.first.computes.both matrix))
  · let raw := copy (OuterPoint.input (k:=k) (isLocal:=true))
    have dims : Prints _ (fun s : OuterPoint k true=>tannerMetadata s.leaf.m (s.leaf.B k)) :=
      raw.second.second.first
    have matrix := raw.first.computes.then_ (actual_selected_payload.reindex OuterPoint.chosen)
    exact dims.second.second.second.second.computes.both (dims.second.first.computes.both
      (dims.second.second.second.first.computes.both matrix))

theorem actual_outer_point_seed (k : Nat) (isLocal : Bool) :
    Computes (OuterPoint.input (k:=k) (isLocal:=isLocal)) (fun s=>s.seed.seed.encode) :=
  (actual_outer_point_source k isLocal).then_ (actual_inner_seed.reindex OuterPoint.seed)

#print axioms actual_outer_point_source
#print axioms actual_outer_point_seed
end SharpETH.GeneralSender.ClauseBank



namespace SharpETH.GeneralSender.ClauseBank
open Paper7 NativeDfsControl Files CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open NativeDfsLeaf.MaskFile (mask)
open Paper7.NativeDfsControl.Exchange.Controller
open ETHSharpOuter.PhysicalGreedy ETHSharpOuter.BinaryLocal

theorem good_bit_is_ranked_none (a : AllEnd) :
    a.goodBit=(rankedFind a.bad a.limit 0).isNone := by
  classical
  have h : ((rankedFind a.bad a.limit 0).isNone=true) ↔ ∀ j<a.limit,a.bad j=false := by
    rw [Option.isNone_iff_eq_none,ranked_none_iff]
    simp
  unfold AllEnd.goodBit
  by_cases B:∀ j<a.limit,a.bad j=false
  · exact (decide_eq_true B).trans ((h.mpr B).symm)
  · have br : (rankedFind a.bad a.limit 0).isNone=false := by
      cases v:(rankedFind a.bad a.limit 0).isNone
      · rfl
      · exact (B (h.mp v)).elim
    exact (decide_eq_false B).trans br.symm

structure LocalInner where
  c : Nat
  d : Nat
  cutoff : Nat
  candidate : Nat
  fit : candidate < 2^(c*d)

def LocalInner.packed (s : LocalInner) : PackedInner :=
  ⟨⟨s.cutoff, packedInput s.c s.d s.candidate⟩,
    badAt s.c s.d s.cutoff (matrixAt s.c s.d s.candidate)⟩

def LocalInner.col (s : LocalInner) (j : Fin (2^s.d)) : LocalCol :=
  ⟨s.c,s.d,s.cutoff,s.candidate,j.val,j.isLt,mask (s.d+1) (2^s.d)⟩

def LocalInner.raw (s : LocalInner) := s.packed.seed.source

theorem exact_local_point_request (s : LocalInner) (j : Fin (2^s.d)) :
    (s.col j).retained.request =
      (render s.packed.state.rw 2 s.packed.state.limit s.packed.state.body
        (acceptScore s.packed.state.bad) 2 j.val).request := by
  unfold RetainedTest.request RetainedTest.ctx
  simp only [LocalInner.col,LocalCol.retained,physicalWord]
  change pair (mask (s.d+1) j.val) (pair (mask (s.d+1) (2^s.d))
      (pair (tally s.cutoff) (serialInput List.ofFn (List.ofFn (matrixAt s.c s.d s.candidate))))) = _
  rw [←packed_frame_bank s.c s.d s.candidate s.fit]
  rfl

/-- Uniform real local-code nested verification from the actual packed
candidate and physical metadata. The machine and all polynomial tariffs
are fixed before inputs; the universal inner loop is fully instantiated. -/
theorem entire_local_candidate :
    ∃ D : Decider, ∃ o : Fin D.k, ∃ A a C e K h L b M f : Nat,
      ∀ s : LocalInner,
        let inner := s.packed.state
        let states := fun j=>(render inner.rw 2 inner.limit inner.body (acceptScore inner.bad) 2 j).encode
        let tariff := fun j=>M*(((render inner.rw 2 inner.limit inner.body
          (acceptScore inner.bad) 2 j).request).length+1)^f
        let start := A*(s.raw.length+1)^a
        let prep := fun j=>C*((false::states j).length+2+1)^e
        let fixed := K*((states 0).length+(states inner.limit).length+1)^h
        let post := L*((states inner.limit).length+1)^b
        ∃ T : Nat→Nat, (∀ j < inner.limit,T j≤tariff j) ∧
        ∃ u ≤ start+1+(fixed+spent states (fun j=>prep j+T j) inner.limit+1+post),
          FileCall.Returns D o (Fields.word s.raw) (Fields.word [rankedGood s.c s.d s.cutoff s.candidate])
            u (max start (max (max fixed (spaceAt states (fun j=>prep j+tariff j) inner.limit)) post)) := by
  obtain ⟨P,p,M,f,point⟩ := actual_local_callback_score
  obtain ⟨D,d,A,a,C,e,K,h,L,b,run⟩ := actual_packed_inner P p
  refine ⟨D,d,A,a,C,e,K,h,L,b,M,f,?_⟩
  intro s inner states tariff start prep fixed post
  choose t ht trace using fun i : Fin (2^s.d) => point (s.col i)
  let T (j : Nat) := if l:j<2^s.d then t ⟨j,l⟩ else 0
  have each : ∀ j < inner.limit,FileCall.Returns P p
      (Fields.word (render inner.rw 2 inner.limit inner.body (acceptScore inner.bad) 2 j).request)
      (Fields.word (mask 2 (acceptScore inner.bad j))) (T j) (tariff j) := by
    intro j hj
    let i : Fin (2^s.d) := ⟨j,hj⟩
    have re := trace i
    have wr := exact_local_point_request s i
    simp only [T,dif_pos (show j<2^s.d from hj)]
    change FileCall.Returns P p (Fields.word (s.col i).retained.request)
      (Fields.word (mask 2 (acceptScore inner.bad j))) (t i)
      (M*((s.col i).retained.request.length+1)^f) at re
    rw [wr] at re
    exact re
  have rate : ∀ j < inner.limit,T j≤tariff j := by
    intro j hj
    let i : Fin (2^s.d) := ⟨j,hj⟩
    have hti := ht i
    change t i ≤ M*((s.col i).retained.request.length+1)^f at hti
    rw [exact_local_point_request s i] at hti
    simpa only [T,dif_pos (show j<2^s.d from hj)] using hti
  obtain ⟨u,hu,finish⟩ := run s.packed T tariff each
  rw [good_bit_is_ranked_none] at finish
  exact ⟨T,rate,u,hu,finish⟩

#print axioms good_bit_is_ranked_none
#print axioms exact_local_point_request
#print axioms entire_local_candidate
end SharpETH.GeneralSender.ClauseBank




namespace SharpETH.GeneralSender.ClauseBank
open Paper7 NativeDfsControl Files CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open NativeDfsLeaf.MaskFile (mask)
open Paper7.NativeDfsControl.Exchange.Controller
open ETHSharpOuter.PhysicalGreedy ETHSharpOuter.BinaryLocal ETHSharpOuter.BinaryWalsh
structure GraphInner where
  c : Nat
  d : Nat
  cutoff : Nat
  candidate : Nat
  fit : candidate < 2^(c*d)

def GraphInner.packed (s : GraphInner) : PackedInner :=
  ⟨⟨s.cutoff, packedInput s.c s.d s.candidate⟩,
    badCharacter s.d s.c s.cutoff s.candidate⟩

def GraphInner.col (s : GraphInner) (j : Fin (2^s.d)) : GraphCol :=
  ⟨s.c,s.d,s.cutoff,s.candidate,j.val,j.isLt,mask (s.d+1) (2^s.d)⟩

def GraphInner.raw (s : GraphInner) := s.packed.seed.source

theorem exact_graph_point_request (s : GraphInner) (j : Fin (2^s.d)) :
    (s.col j).retained.request =
      (render s.packed.state.rw 2 s.packed.state.limit s.packed.state.body
        (acceptScore s.packed.state.bad) 2 j.val).request := by
  unfold RetainedTest.request RetainedTest.ctx
  simp only [GraphInner.col,GraphCol.retained,physicalWord]
  change pair (mask (s.d+1) j.val) (pair (mask (s.d+1) (2^s.d))
      (pair (tally s.cutoff) (serialInput List.ofFn (List.ofFn (matrixAt s.c s.d s.candidate))))) = _
  rw [←packed_frame_bank s.c s.d s.candidate s.fit]
  rfl

/-- Uniform real Walsh graph nested verification from the actual packed
candidate and physical metadata. The machine and all polynomial tariffs
are fixed before inputs; the universal inner loop is fully instantiated. -/
theorem entire_graph_candidate :
    ∃ D : Decider, ∃ o : Fin D.k, ∃ A a C e K h L b M f : Nat,
      ∀ s : GraphInner,
        let inner := s.packed.state
        let states := fun j=>(render inner.rw 2 inner.limit inner.body (acceptScore inner.bad) 2 j).encode
        let tariff := fun j=>M*(((render inner.rw 2 inner.limit inner.body
          (acceptScore inner.bad) 2 j).request).length+1)^f
        let start := A*(s.raw.length+1)^a
        let prep := fun j=>C*((false::states j).length+2+1)^e
        let fixed := K*((states 0).length+(states inner.limit).length+1)^h
        let post := L*((states inner.limit).length+1)^b
        ∃ T : Nat→Nat, (∀ j < inner.limit,T j≤tariff j) ∧
        ∃ u ≤ start+1+(fixed+spent states (fun j=>prep j+T j) inner.limit+1+post),
          FileCall.Returns D o (Fields.word s.raw) (Fields.word [goodStream s.d s.c s.cutoff s.candidate])
            u (max start (max (max fixed (spaceAt states (fun j=>prep j+tariff j) inner.limit)) post)) := by
  obtain ⟨P,p,M,f,point⟩ := actual_graph_callback_score
  obtain ⟨D,d,A,a,C,e,K,h,L,b,run⟩ := actual_packed_inner P p
  refine ⟨D,d,A,a,C,e,K,h,L,b,M,f,?_⟩
  intro s inner states tariff start prep fixed post
  choose t ht trace using fun i : Fin (2^s.d) => point (s.col i)
  let T (j : Nat) := if l:j<2^s.d then t ⟨j,l⟩ else 0
  have each : ∀ j < inner.limit,FileCall.Returns P p
      (Fields.word (render inner.rw 2 inner.limit inner.body (acceptScore inner.bad) 2 j).request)
      (Fields.word (mask 2 (acceptScore inner.bad j))) (T j) (tariff j) := by
    intro j hj
    let i : Fin (2^s.d) := ⟨j,hj⟩
    have re := trace i
    have wr := exact_graph_point_request s i
    simp only [T,dif_pos (show j<2^s.d from hj)]
    change FileCall.Returns P p (Fields.word (s.col i).retained.request)
      (Fields.word (mask 2 (acceptScore inner.bad j))) (t i)
      (M*((s.col i).retained.request.length+1)^f) at re
    rw [wr] at re
    exact re
  have rate : ∀ j < inner.limit,T j≤tariff j := by
    intro j hj
    let i : Fin (2^s.d) := ⟨j,hj⟩
    have hti := ht i
    change t i ≤ M*((s.col i).retained.request.length+1)^f at hti
    rw [exact_graph_point_request s i] at hti
    simpa only [T,dif_pos (show j<2^s.d from hj)] using hti
  obtain ⟨u,hu,finish⟩ := run s.packed T tariff each
  rw [good_bit_is_ranked_none] at finish
  exact ⟨T,rate,u,hu,finish⟩

#print axioms exact_graph_point_request
#print axioms entire_graph_candidate
end SharpETH.GeneralSender.ClauseBank



namespace SharpETH.GeneralSender.ClauseBank
open Paper7 NativeDfsControl Files CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open NativeDfsLeaf.MaskFile (mask)
open Paper7.NativeDfsControl.Exchange.Controller
open ETHSharpOuter.PhysicalGreedy ETHSharpOuter.BinaryLocal ETHSharpOuter.BinaryCodeParams

def OuterPoint.localInner {k : Nat} (s : OuterPoint k true) : LocalInner :=
  ⟨s.rowCount,s.rowWidth,s.threshold,s.n,s.fit⟩

/-- FileCall composer that issues a checked physical nested scorer, then
encodes its actual return bit as the outer two-bit comparator score.
Only the source positive leaf and measured current rank are in the
input; the source witness tables are never precomputed on the caller's
behalf. Exact solver time and space remain distinct input parameters. -/
theorem actual_outer_local_composition (k : Nat) (D : Decider) (d : Fin D.k) :
    ∃ Z : Decider, ∃ z : Fin Z.k, ∃ A a L b : Nat,
      ∀ (s : OuterPoint k true) (t W : Nat),
        FileCall.Returns D d (Fields.word s.localInner.raw)
          (Fields.word [rankedGood s.rowCount s.rowWidth s.threshold s.n]) t W →
        let P := A*(s.input.length+1)^a
        ∃ u≤P+1+t+1+L*2^b,
          FileCall.Returns Z z (Fields.word s.input)
            (Fields.word (mask 2 (acceptScore
              (rankedGood s.rowCount s.rowWidth s.threshold) s.n))) u (max (max P W) (L*2^b)) := by
  obtain ⟨B,bs,A,a,before⟩ := actual_outer_point_source k true
  have code : Prints (fun x : Bool=>[x]) (fun x=>mask 2 (if x then 0 else 1)) :=
    actual_score_bit (fun x=>if x then 0 else 1) 2
  obtain ⟨F,fs,L,b,after_⟩ := code.computes
  let BD := call B bs D
  let ds := slot bs d
  refine ⟨call BD ds F,slot ds fs,A,a,L,b,?_⟩
  intro s t W exec
  obtain ⟨g,hg,first⟩ := before s
  change FileCall.Returns B bs (Fields.word s.input)
    (Fields.word s.localInner.raw) g (A*(s.input.length+1)^a) at first
  obtain ⟨u,hu,joined⟩ := FileCall.executed B bs D d _ _ _ g t _ _ first exec
  obtain ⟨v,hv,last_⟩ := after_ (rankedGood s.rowCount s.rowWidth s.threshold s.n)
  change FileCall.Returns F fs
    (Fields.word [rankedGood s.rowCount s.rowWidth s.threshold s.n])
    (Fields.word (mask 2 (acceptScore (rankedGood s.rowCount s.rowWidth s.threshold) s.n)))
    v (L*2^b) at last_
  have rateV : v≤L*2^b := hv
  obtain ⟨q,hq,closed⟩ := FileCall.executed BD ds F fs _ _ _ u v _ _ joined last_
  exact ⟨q,by omega,closed⟩

#print axioms actual_outer_local_composition
end SharpETH.GeneralSender.ClauseBank

namespace SharpETH.GeneralSender.ClauseBank
open Paper7 NativeDfsControl Files CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open NativeDfsLeaf.MaskFile (mask)
open Paper7.NativeDfsControl.Exchange.Controller
open ETHSharpOuter.PhysicalGreedy ETHSharpOuter.BinaryLocal ETHSharpOuter.BinaryCodeParams ETHSharpOuter.BinaryWalsh

def OuterPoint.graphInner {k : Nat} (s : OuterPoint k false) : GraphInner :=
  ⟨s.rowCount,s.rowWidth,s.threshold,s.n,s.fit⟩

/-- FileCall composer that issues a checked physical nested scorer, then
encodes its actual return bit as the outer two-bit comparator score.
Only the source positive leaf and measured current rank are in the
input; the source witness tables are never precomputed on the caller's
behalf. Exact solver time and space remain distinct input parameters. -/
theorem actual_outer_graph_composition (k : Nat) (D : Decider) (d : Fin D.k) :
    ∃ Z : Decider, ∃ z : Fin Z.k, ∃ A a L b : Nat,
      ∀ (s : OuterPoint k false) (t W : Nat),
        FileCall.Returns D d (Fields.word s.graphInner.raw)
          (Fields.word [goodStream s.rowWidth s.rowCount s.threshold s.n]) t W →
        let P := A*(s.input.length+1)^a
        ∃ u≤P+1+t+1+L*2^b,
          FileCall.Returns Z z (Fields.word s.input)
            (Fields.word (mask 2 (acceptScore
              (goodStream s.rowWidth s.rowCount s.threshold) s.n))) u (max (max P W) (L*2^b)) := by
  obtain ⟨B,bs,A,a,before⟩ := actual_outer_point_source k false
  have code : Prints (fun x : Bool=>[x]) (fun x=>mask 2 (if x then 0 else 1)) :=
    actual_score_bit (fun x=>if x then 0 else 1) 2
  obtain ⟨F,fs,L,b,after_⟩ := code.computes
  let BD := call B bs D
  let ds := slot bs d
  refine ⟨call BD ds F,slot ds fs,A,a,L,b,?_⟩
  intro s t W exec
  obtain ⟨g,hg,first⟩ := before s
  change FileCall.Returns B bs (Fields.word s.input)
    (Fields.word s.graphInner.raw) g (A*(s.input.length+1)^a) at first
  obtain ⟨u,hu,joined⟩ := FileCall.executed B bs D d _ _ _ g t _ _ first exec
  obtain ⟨v,hv,last_⟩ := after_ (goodStream s.rowWidth s.rowCount s.threshold s.n)
  change FileCall.Returns F fs
    (Fields.word [goodStream s.rowWidth s.rowCount s.threshold s.n])
    (Fields.word (mask 2 (acceptScore (goodStream s.rowWidth s.rowCount s.threshold) s.n)))
    v (L*2^b) at last_
  have rateV : v≤L*2^b := hv
  obtain ⟨q,hq,closed⟩ := FileCall.executed BD ds F fs _ _ _ u v _ _ joined last_
  exact ⟨q,by omega,closed⟩

#print axioms actual_outer_graph_composition
end SharpETH.GeneralSender.ClauseBank


namespace SharpETH.GeneralSender.ClauseBank
open Paper7 NativeDfsControl Files CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open NativeDfsLeaf.MaskFile (mask)
open ETHSharpOuter.BinaryLocal ETHSharpOuter.BinaryWalsh

/-- Instantiate the actual nested checker for each live outer local rank;
the caller only reads that rank and retained canonical source metadata.
Keep full per-candidate rates in the two underlying declarations. -/
theorem actual_local_outer_callback (k : Nat) :
    ∃ D : Decider, ∃ d : Fin D.k, ∀ s : OuterPoint k true, ∃ t W : Nat,
      FileCall.Returns D d (Fields.word s.input)
        (Fields.word (mask 2 (acceptScore (rankedGood s.rowCount s.rowWidth s.threshold) s.n))) t W := by
  obtain ⟨L,l,A,a,C,e,K,h,F,b,M,f,verify⟩ := entire_local_candidate
  obtain ⟨D,d,A_,a_,B,b_,wrap⟩ := actual_outer_local_composition k L l
  refine ⟨D,d,?_⟩
  intro s
  obtain ⟨T,rate,t,clock,result⟩ := verify s.localInner
  obtain ⟨u,elapsed,run_⟩ := wrap s t _ result
  exact ⟨u,_,run_⟩

/-- The uniform graph verification callback, using actual shifted Walsh
point computation for each kept rank rather than a literal truth table. -/
theorem actual_graph_outer_callback (k : Nat) :
    ∃ D : Decider, ∃ d : Fin D.k, ∀ s : OuterPoint k false, ∃ t W : Nat,
      FileCall.Returns D d (Fields.word s.input)
        (Fields.word (mask 2 (acceptScore (goodStream s.rowWidth s.rowCount s.threshold) s.n))) t W := by
  obtain ⟨L,l,A,a,C,e,K,h,F,b,M,f,verify⟩ := entire_graph_candidate
  obtain ⟨D,d,A_,a_,B,b_,wrap⟩ := actual_outer_graph_composition k L l
  refine ⟨D,d,?_⟩
  intro s
  obtain ⟨T,rate,t,clock,result⟩ := verify s.graphInner
  obtain ⟨u,elapsed,run_⟩ := wrap s t _ result
  exact ⟨u,_,run_⟩

#print axioms actual_local_outer_callback
#print axioms actual_graph_outer_callback
end SharpETH.GeneralSender.ClauseBank
