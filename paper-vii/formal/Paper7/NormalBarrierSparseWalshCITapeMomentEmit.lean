import Paper7.NormalBarrierSparseWalshCITapeMomentTerms

/-! The unmasked worker physically generates all of its short masked
tickets. For a flipped channel the same worker writes only that one
negative contribution. The branch, key and signed numerator all come
from the currently scanned coefficient record. -/
noncomputable section
namespace Paper7.NormalBarrier.SparseWalshCI.MomentRows
open NativeDfsControl NativeDfsControl.Files NativeBinary CircuitLanguages CircuitLanguages.Preparation
open MainUniform MainUniform.Numbers TapeSeed RawJobs

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 8000 in
theorem short (t:ℕ) (tp:0<t):Computes (@Raw.file t) (program t).header ∧ Computes (@Raw.file t) (program t).emit := by
  let src:=@Raw.file t;let p:=@Raw.p t
  have data:Computes src src:=(copy src).computes
  have held:Computes src (Origin.source∘p):=data.first
  obtain ⟨_,q,v,w,kw⟩:=dims t tp held
  have ch:N src Raw.channel:=data.second.second.first
  have ix:Words.Out src (fun r=>r.p.B t+1) (fun r=>(r.index:ℤ)):=data.second.second.second.first
  have f:N src (@mask t):=rem_ ch v (fun _=>Nat.succ_pos _)
  have s:N src (@seed t):=rem_ (quot ch v (fun _=>Nat.succ_pos _)) q (fun r=>Nat.two_pow_pos _)
  have sc (r:Raw t):seed r≤seeds r.p t:=(Nat.mod_lt _ (Nat.two_pow_pos _)).le
  have fc (r:Raw t):mask r≤masks r.p:=(Nat.mod_lt _ (Nat.succ_pos _)).le
  have real_:=register_ t tp
  have two:Words.Out src (fun r=>W r.p t) (fun r=>base r+base r):=Words.arithmetic src _ _ _ .add real_ real_
  have neg:Words.Out src (fun r=>W r.p t) (fun r=>-base r):=by
    apply (Words.arithmetic src _ _ _ .sub (Taylor.zero_ src _ w) real_).congr;intro r;simp [Words.operation,p]
  have keyFlip:=key_ t tp held s f ix sc fc
  have single:Computes src (fun r=>Scratch.Map.record (wire (W r.p t) (flipped r))):=ticket_ keyFlip neg
  let I:=Σr:Raw t,Fin (masks r.p)
  let arg:=fun z:I=>Files.pair (src z.1) (tally z.2.val)
  let from_:=fun z:I=>z.1
  have old:Computes arg (src∘from_):=(copy arg).computes.first
  have fi:N arg (fun z=>z.2.val):=(copy arg).computes.second
  have ki:=key_ t tp (old.then_ (held.reindex from_)) (old.then_ (s.reindex from_)) fi
    (old.then_ (ix.reindex from_)) (fun z=>sc z.1) (fun z=>z.2.isLt.le)
  have value:Words.Out arg (fun z=>W z.1.p t) (fun z=>if z.2.val=0 then base z.1+base z.1 else base z.1):=by
    apply (Loops.choose (equals fi (const arg 0)) (old.then_ (two.reindex from_)) (old.then_ (real_.reindex from_))).congr
    intro z;by_cases h:z.2.val=0 <;>simp [h,from_,I]
  let part:=fun (r:Raw t) (j:Fin (masks r.p))=>Scratch.Map.record (wire (W r.p t) (original r j.val))
  have sample:Computes arg (fun z:I=>part z.1 z.2):=ticket_ ki value
  have many:=Records.joined_ src (fun r=>masks r.p) part v sample
  refine ⟨TapeGroup.boxed kw,?_⟩
  apply (Loops.choose (equals f (const src 0)) many single).congr
  intro r;by_cases h:mask r=0
  · simp only [program,terms,h,decide_true,if_true,Scratch.Map.records,List.map_ofFn,List.flatMap_def,part,Function.comp_def]
  · simp [program,terms,h,Scratch.Map.records]

theorem term_width {t:ℕ} (r:Raw t) (a:SignedGroup.Entry) (mem:a∈terms r):a.1.length=keyWidth r.p t := by
  unfold terms at mem;split at mem
  · obtain ⟨j,rfl⟩:=List.mem_ofFn.mp mem;exact key_size .. 
  · rw [List.mem_singleton] at mem;subst a;exact key_size ..

theorem file (p:Origin) (t:ℕ):MapRows.result (program t) (jobs p t)=SignedGroup.source (W p t) (keyWidth p t) (all_ p t) := by
  have same:∀x∈jobs p t,x.p=p:=fun x hx=>(members p t x hx).1
  have body (rs:List (Raw t)) (uniform:∀r∈rs,r.p=p):
      rs.flatMap (program t).emit=Scratch.Map.records ((rs.flatMap terms).map (wire (W p t))) := by
    induction rs with
    | nil=>rfl
    | cons r rs ih=>
      change Scratch.Map.records ((terms r).map (wire (W r.p t)))++rs.flatMap (program t).emit=_
      rw [uniform r (by simp),ih (fun a h=>uniform a (List.mem_cons_of_mem _ h))]
      simp only [List.flatMap_cons,List.map_append,Scratch.Map.records,List.flatMap_append]
  have start:(jobs p t).head?.elim [] (program t).header=Scratch.Map.record (tally (keyWidth p t)):=by
    cases h:jobs p t with
    | nil=>exact (RawJobs.nonempty p t h).elim
    | cons a xs=>have origin:=same a (h ▸ List.mem_cons_self);change Scratch.Map.record (tally (keyWidth a.p t))=_;rw [origin]
  unfold MapRows.result;rw [start,body _ same]
  simp only [SignedGroup.source,TapeFold.file,TapeSort.setup,RecordScan.file,all_,List.map_map,Function.comp_def];rfl

end Paper7.NormalBarrier.SparseWalshCI.MomentRows
#print axioms Paper7.NormalBarrier.SparseWalshCI.MomentRows.short
#print axioms Paper7.NormalBarrier.SparseWalshCI.MomentRows.file

