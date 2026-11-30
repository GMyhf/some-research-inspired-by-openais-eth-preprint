import Paper7.CircuitBlocksSparseCSPRequests

noncomputable section
namespace Paper7.CircuitBlocks.SparseCSP
open Boundary Boundary.BlockEntry Boundary.Deployment
open NativeDfsControl NativeDfsControl.Files CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
attribute [local irreducible] Files.Prints FileCall.Returns

theorem lower_file {α:Type} {src:α→Files.Word} {n m:α→ℕ} {a b:α→Files.Word}
    (n_:Prints src (fun x=>tally (n x))) (m_:Prints src (fun x=>tally (m x)))
    (yes:Prints src a) (no:Prints src b) : Prints src (fun x=>if n x<m x then a x else b x) := by
  apply ((difference m_ n_).ifEmpty no yes).congr
  intro x
  simp only [Files.tally,List.length_replicate]
  by_cases h:n x<m x <;> simp [h,Nat.sub_eq_zero_iff_le,not_le] at *

theorem physical_eq {α:Type} {src xs:α→Files.Word} (inp:Prints src xs) :
    Prints src (fun x=>[false,false,equality (xs x)]) := by
  obtain ⟨D,o,f,A,e,clock,out⟩:=equality_file
  have base:Prints src (fun x=>Fields.bits (Fields.word (xs x))):=inp.congr (fun _=>(Fields.bits_word _).symm)
  have eq:Prints src (fun x=>[true,false,equality (xs x)]):=by
    apply base.raw clock;intro x;exact (congrArg Fields.bits (out _)).trans (Fields.bits_word _)
  exact ((eq.then_ (dropOne (fun _:α=>true) (fun x=>[false,equality (xs x)]))).tag false)

theorem inactive_file : Prints (Job.old∘(Subtype.val:Inactive→Job)) (Job.result∘Subtype.val) := by
  let src:=Job.old∘(Subtype.val:Inactive→Job)
  have n:=num.reindex (Subtype.val:Inactive→Job)
  have v:=predicates.reindex (Subtype.val:Inactive→Job)
  have w:Prints src (fun q:Inactive=>tally q.val.x.w):=(par 1).reindex Subtype.val
  have b:Prints src (fun q:Inactive=>tally q.val.x.b):=(par 3).reindex Subtype.val
  have spin:Prints src (fun q:Inactive=>q.val.spins):=(copy Job.old).second.second.reindex Subtype.val
  let one:=constant src [false,false,true]
  let two:=constant src [false,true,false]
  have owned:=spin.ifEmpty two one
  have other_:=lower_file n b one (physical_eq spin)
  apply (lower_file n (unary_add v w) owned other_).congr
  intro c
  change (if c.val.i.val<c.val.x.v+c.val.x.w then (if c.val.spins.length=0 then [false,true,false] else [false,false,true]) else
    (if c.val.i.val<c.val.x.b then [false,false,true] else [false,false,equality c.val.spins])) = false::(BitStream.low 2 (c.val.x.amount c.val.p.eval c.val.i c.val.spins) []).reverse
  rw [inactive_amount,other]
  by_cases h:c.val.spins=[]
  · have len:=List.length_eq_zero_iff.mpr h
    rw [if_pos h,if_pos len]
    split_ifs <;> first | rfl | (cases equality c.val.spins <;> rfl)
  · have len:=fun z=>h (List.length_eq_zero_iff.mp z)
    rw [if_neg h,if_neg len]
    split_ifs <;> first | rfl | (cases equality c.val.spins <;> rfl)

theorem activated : Prints Job.old (fun q=>[decide (q.i.val<q.x.v)]) :=
  (lower_file num predicates (constant _ [true]) (constant _ [false])).congr (fun q=>by by_cases h:q.i.val<q.x.v <;> simp [h])

theorem all_jobs (D:Decider) (o:Fin D.k) :
    ∃L:Decider,∃l:Fin L.k,∃A e:ℕ,∀(q:Job) (T W:ℕ),Evaluates q.p D o T W→
    let P:=A*(q.old.length+1)^e
    ∃u≤P+T,FileCall.Returns L l (Fields.word q.old) (Fields.word q.result) u (P+W) := by
  obtain ⟨E,e,B,b,eq⟩:=inactive_file.returns
  obtain ⟨F,f,H,h,act⟩:=active_machine D o
  let left_:Routines.Routine:=⟨E,e⟩;let right_:Routines.Routine:=⟨F,f⟩
  obtain ⟨choice,G,g,route⟩:=Routines.marked left_ right_
  have tagged:Prints Job.old (fun q=>decide (q.i.val<q.x.v)::q.old):=activated.append (copy Job.old)
  obtain ⟨L,l,K,k,start⟩:=forward tagged choice.device choice.out
  have pay:PolyBound (fun n=>K*(n+1)^k+1+G*(n+1)^g+B*(n+1)^b+H*(n+2)^h):=by
    repeat' first | exact PolyBound.identity | apply PolyBound.constant | apply PolyBound.add | apply PolyBound.mul | apply PolyBound.pow
  obtain ⟨A,e0,cost⟩:=pay
  refine ⟨L,l,A,e0,?_⟩
  intro q T W program
  let n:=q.old.length
  let localFee:=B*(n+1)^b+H*(n+2)^h
  let P:=A*(n+1)^e0
  have enough:K*(n+1)^k+1+G*(n+1)^g+localFee≤P:=by simpa only [localFee,Nat.add_assoc] using cost n
  let flag:=decide (q.i.val<q.x.v)
  have chosen:∃t≤localFee+T,(if flag then right_ else left_).takes q.old q.result t (localFee+W):=by
    by_cases yes:q.i.val<q.x.v
    · rw [show flag=true from decide_eq_true yes,if_pos rfl]
      obtain ⟨t,ht,hit⟩:=act ⟨q,yes⟩ T W program
      refine ⟨t,ht.trans (Nat.add_le_add_right (Nat.le_add_left ..) _),space_mono hit (Nat.add_le_add_right (Nat.le_add_left ..) _)⟩
    · rw [show flag=false from decide_eq_false yes,if_neg Bool.noConfusion]
      obtain ⟨t,ht,hit⟩:=eq ⟨q,yes⟩
      change t≤B*(n+1)^b at ht
      refine ⟨t,by dsimp [localFee];omega,space_mono hit ?_⟩
      change t≤localFee+W;dsimp [localFee];omega
  obtain ⟨t,ht,hit⟩:=chosen
  obtain ⟨r,hr,did⟩:=route flag q.old q.result t (localFee+W) hit
  obtain ⟨s,hs,done_⟩:=start q (Fields.word q.result) r (G*(n+1)^g+(localFee+W)) did
  change s≤K*(n+1)^k+1+r at hs
  change r≤G*(n+1)^g+t at hr
  exact ⟨s,by change s≤P+T;omega,space_mono done_ (by change max (K*(n+1)^k) (G*(n+1)^g+(localFee+W))≤P+W;omega)⟩

end Paper7.CircuitBlocks.SparseCSP
#print axioms Paper7.CircuitBlocks.SparseCSP.all_jobs
