import Paper7.NormalBarrierModulusPhysicalWorker
/-! Single bounded-width candidate cursor. The outer loop stops on its
actual overflow bit. The inner degree search is billed on every live
candidate, with workspace reused at its original tape coordinates. -/
noncomputable section
namespace Paper7.NormalBarrier.BinaryModulus.Physical.ModulusScan.Search
open NativeDfsControl NativeDfsControl.Files NativeDfsLeaf.MaskFile
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages FiniteControl

theorem iteration:∃D:Decider,∃o:Fin D.k,∃K e:ℕ,∀k,0<k→
    let P:=K*(k+1)^e
    ∃u≤2^(k+k/2)*P,FileCall.Returns D o (Fields.word (state k 0)) (Fields.word (state k (2^k))) u P:=by
  obtain ⟨D,o,A,a,one⟩:=worker
  obtain ⟨Z,z,B,b,all_⟩:=Exchange.Controller.bounded D o
  have polynomial:PolyBound (fun k=>B*(3*k+2)^b+116*(3*k+2)+28*(A*(k+1)^a)):=by
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨K,e,cap⟩:=polynomial;refine ⟨Z,z,K,e,?_⟩;intro k hk
  let L:=3*k+1;let Q:=2^k;let R:=2^(k/2);let S:=A*(k+1)^a;let P:=K*(k+1)^e
  let V:=B*(L+1)^b;let F:=116*(L+1)
  have qpos:0<Q:=by dsimp [Q];positivity
  have rpos:0<R:=by dsimp [R];positivity
  have bounds:V+F+28*S≤P:=cap k
  have do_ (j:ℕ) (hj:j<Q):∃u≤R*S,FileCall.Returns D o (Fields.word (false::state k j))
      (Fields.word (decide (j+1=Q)::state k (j+1))) u S:=one ⟨k,j,hk,hj⟩
  obtain ⟨u,clk,ok⟩:=all_ Q (state k) L (R*S) S qpos (fun j _=>state_size k j) do_
  have source_:2^(k+k/2)=Q*R:=pow_add ..
  have vr:V≤Q*R*V:=Nat.le_mul_of_pos_left _ (Nat.mul_pos qpos rpos)
  have fr:F≤R*F:=Nat.le_mul_of_pos_left _ rpos
  have work:u≤(Q*R)*P:=calc
    u≤V+Q*(F+28*(R*S)):=clk
    _≤Q*R*V+Q*(R*F+28*(R*S)):=Nat.add_le_add vr (Nat.mul_le_mul_left Q (Nat.add_le_add_right fr _))
    _=(Q*R)*(V+F+28*S):=by ring
    _≤(Q*R)*P:=Nat.mul_le_mul_left _ bounds
  exact ⟨u,source_.symm ▸ work,space_mono ok (show V+16*S≤P by omega)⟩

theorem initial_file:Prints tally (fun k=>state k 0):=by
  have bits:Prints tally (fun k=>mask k 0):=(substitute tally (fun _=>[false])).congr (fun k=>by
    rw [←List.map_eq_flatMap,List.map_const',mask,NativeBinary.low_zero];simp only [tally,List.length_replicate])
  exact bits.both (constant tally [])

end Paper7.NormalBarrier.BinaryModulus.Physical.ModulusScan.Search
#print axioms Paper7.NormalBarrier.BinaryModulus.Physical.ModulusScan.Search.iteration
#print axioms Paper7.NormalBarrier.BinaryModulus.Physical.ModulusScan.Search.initial_file

