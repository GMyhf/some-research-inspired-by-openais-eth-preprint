import Paper7.NormalBarrierSparseWalshCITapeMarkedRows

/-! Broadcast one actually computed short header over a long streamed
file. The fold retains the header on its work tape and calls the local
program on each actual row. The header is collected only once. -/
namespace Paper7.NormalBarrier.SparseWalshCI.Broadcast
open NativeDfsControl NativeDfsControl.Files CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
def worker (tag:S→Word) (row:R→Word) (f:S→R→Word):TapeFold.Spec S R:=
  ⟨tag,row,fun _=>[],fun s _=>s,f,fun _=>[]⟩
theorem local_ (tag:S→Word) (row:R→Word) (f:S→R→Word)
    (body:Computes (fun a:S×R=>Files.pair (tag a.1) (row a.2)) (fun a=>f a.1 a.2)):
    TapeFold.Ordinary (worker tag row f):=
  ⟨(constant _ []).computes,(copy (TapeFold.pair (worker tag row f))).computes.first,body,(constant _ []).computes⟩
theorem process (tag:S→Word) (row:R→Word) (f:S→R→Word) (s:S) (rs:List R):
    TapeFold.process (worker tag row f) s rs=(s,rs.flatMap (f s)) := by
  induction rs with
  | nil=>rfl
  | cons r rs ih=>change ((TapeFold.process (worker tag row f) s rs).1,f s r++(TapeFold.process (worker tag row f) s rs).2)=_
                  rw [ih];rfl
theorem sizes (tag:S→Word) (row:R→Word) (f:S→R→Word) (s:S) (rs:List R) (M:ℕ)
    (h:(tag s).length≤M) (rows:∀r∈rs,(row r).length≤M) (writes:∀r∈rs,(f s r).length≤M):
    TapeFold.sizes (worker tag row f) M s rs := by
  induction rs with
  | nil=>exact h
  | cons r rs ih=>exact ⟨h,rows r (by simp),writes r (by simp),ih
      (fun a ha=>rows a (List.mem_cons_of_mem r ha)) (fun a ha=>writes a (List.mem_cons_of_mem r ha))⟩
theorem stage {α S R:Type} (src:α→Word) (tag:S→Word) (row:R→Word) (f:S→R→Word)
    (s:α→S) (rs:α→List R)
    (body:Computes (fun a:S×R=>Files.pair (tag a.1) (row a.2)) (fun a=>f a.1 a.2))
    (small:MarkedRows.compact src (fun a=>tag (s a)::(rs a).map row)):
    LinearPipeline.Stage src (fun a=>Scratch.Map.record (tag (s a))++Scratch.Map.records ((rs a).map row))
      (fun a=>(rs a).flatMap (f (s a))) := by
  obtain ⟨K,k,sc⟩:=small
  obtain ⟨G,g,write⟩:=body.size_bound
  obtain ⟨D,o,A,e,run⟩:=TapeFold.input_time (worker tag row f) (local_ tag row f body)
  let L:=fun n:ℕ=>K*(n+1)^k
  let bound:=fun n:ℕ=>L n+G*(3*L n+2)^g
  have fee:PolyBound (fun n=>A*(bound n+1)^e):=by
    dsimp only [bound,L];repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨P,p,price⟩:=fee
  refine ⟨D,o,P,p,?_⟩;intro a
  let n:=(src a).length
  have hs:(tag (s a)).length≤L n:=sc a _ (by simp)
  have hr (r:R) (h:r∈rs a):(row r).length≤L n:=sc a _ (List.mem_cons_of_mem _ (List.mem_map_of_mem h))
  have first:L n≤bound n:=Nat.le_add_right .. 
  have chunks (r:R) (h:r∈rs a):(f (s a) r).length≤bound n:=by
    have z:=write (s a,r)
    change (f (s a) r).length≤G*((Files.pair (tag (s a)) (row r)).length+1)^g at z
    have room:(Files.pair (tag (s a)) (row r)).length+1≤3*L n+2:=by rw [NativeDfsLeaf.Product.pair_size];have q:=hr r h;omega
    exact z.trans ((Nat.mul_le_mul_left G (Nat.pow_le_pow_left room g)).trans (Nat.le_add_left ..))
  obtain ⟨u,cu,ret⟩:=run (bound n) (s a) (rs a) (sizes tag row f _ _ _ (hs.trans first) (fun r h=>(hr r h).trans first) chunks)
    (Nat.zero_le _) (Nat.zero_le _)
  have out:TapeFold.result (worker tag row f) (s a) (rs a)=(rs a).flatMap (f (s a)):=by
    unfold TapeFold.result;rw [process];exact List.append_nil _
  rw [out] at ret
  exact ⟨u,cu.trans (Nat.mul_le_mul_left _ (price n)),ret⟩

end Paper7.NormalBarrier.SparseWalshCI.Broadcast
#print axioms Paper7.NormalBarrier.SparseWalshCI.Broadcast.stage

