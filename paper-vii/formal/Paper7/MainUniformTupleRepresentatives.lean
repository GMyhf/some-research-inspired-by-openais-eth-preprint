import Paper7.MainUniformTupleScanSource

/-! For each legal tuple and each local accumulation row, recover the full
variable mask by substituting that row for its group's representative. The
representatives of all foreign groups are read from genuine first passes. -/
noncomputable section
namespace Paper7.MainUniform.TupleScan
open NativeDfsControl NativeDfsControl.Files NativeBinary Numbers Labels Scope ScanLayout ScanEntries FilterRank
open Characters MeasurementFiles MeasurementVector MainMeasurements MainGroups MainScan

namespace Query
def repID (q:Query) (g:Fin q.p.c.r):Fin (q.group g).total:=
  ⟨firstCode (q.group g).hit-1,by
    unfold firstCode;cases h:(List.finRange (q.group g).total).find? (q.group g).hit with
    | none=>exact Nat.two_pow_pos _
    | some a=>simpa only [Option.elim_some,Nat.add_sub_cancel] using a.isLt⟩
def rep (q:Query) (g:Fin q.p.c.r):=(q.group g).assignment (q.repID g)
theorem winning (q:Query) (ready:q.ready=true) (g:Fin q.p.c.r):
    (MainScan.first (layout q.p.c q.p.lo q.p.k q.p.t).order (measure (layout q.p.c q.p.lo q.p.k q.p.t).C q.p.c.Size (layout q.p.c q.p.lo q.p.k q.p.t).norm) q.tag g).1=some (q.rep g):=by
  have choice:(q.group g).winner.map (q.group g).assignment = _ :=(q.group g).first_pass (q.tag g) rfl
  change (q.group g).winner.map (q.group g).assignment=(MainScan.first (layout q.p.c q.p.lo q.p.k q.p.t).order
    (measure (layout q.p.c q.p.lo q.p.k q.p.t).C q.p.c.Size (layout q.p.c q.p.lo q.p.k q.p.t).norm) q.tag g).1 at choice
  rw [←choice]
  have yes:=of_decide_eq_true ready g
  cases at_:(q.group g).winner with
  | none=>change (List.finRange (q.group g).total).find? (q.group g).hit=none at at_;simp only [firstCode,at_,Option.elim_none,Nat.lt_irrefl] at yes
  | some i=>
    simp only [Option.map_some];unfold rep repID
    congr 2;apply Fin.ext;change i.val=(firstCode (q.group g).hit)-1
    change (List.finRange (q.group g).total).find? (q.group g).hit=some i at at_;simp [firstCode,at_]
end Query

structure Candidate where
  q : Query
  g : Fin q.p.c.r
  i : Fin (q.group g).total
namespace Candidate
def source (a:Candidate):Word:=pair a.q.source (pair (tally a.g.val) (tally a.i.val))
def rank (a:Candidate): (g:Fin a.q.p.c.r)→Fin (a.q.group g).total:=Function.update a.q.repID a.g a.i
def assignment (a:Candidate) (g:Fin a.q.p.c.r):=(a.q.group g).assignment (a.rank g)
def global (a:Candidate):Finset (Fin a.q.p.c.V):=joinBits (coordinates a.q.p.c a.q.p.t) a.assignment
def mask (a:Candidate):Word:=List.ofFn (fun v=>decide (v∈a.global))
def used (a:Candidate):Bool:=a.q.ready && (a.q.group a.g).eligible a.i

theorem rank_value (a:Candidate) (g:Fin a.q.p.c.r):(a.rank g).val=if g=a.g then a.i.val else (a.q.repID g).val:=by
  by_cases where_:g=a.g
  · subst g;simp [rank]
  · simp only [rank,Function.update_of_ne where_,if_neg where_]

theorem as_update (a:Candidate):a.assignment=Function.update a.q.rep a.g ((a.q.group a.g).assignment a.i):=by
  funext g;by_cases at_:g=a.g
  · subst g;simp only [assignment,rank,Function.update_self]
  · simp only [assignment,rank,Function.update_of_ne at_,Query.rep]

abbrev Col:=Σa:Candidate,Fin a.q.p.c.V
def groupOf (z:Col):Fin z.1.q.p.c.r:=z.1.q.p.c.vgroup z.2 z.1.q.p.t
def localMask (z:Col):Fin z.1.q.p.c.V→Bool:=block z.1.q.p.c.toSource z.1.q.p.t (groupOf z)
def member_ (z:Col):active (localMask z):=⟨z.2,by simp [active,localMask,block,groupOf]⟩
def localID (z:Col):Fin (members z.1.q.p.c z.1.q.p.t (groupOf z)).card:=FilterRank.rank (localMask z) (member_ z)
theorem physical_name (z:Col):coordinates z.1.q.p.c z.1.q.p.t ⟨groupOf z,localID z⟩=z.2:=
  congrArg Subtype.val ((ordinal (localMask z)).symm_apply_apply (member_ z))

theorem global_bit (z:Col):((z.1.rank (groupOf z)).val.testBit (localID z).val)=decide (z.2∈z.1.global):=by
  have same:z.2∈z.1.global↔localID z∈z.1.assignment (groupOf z):=by
    change z.2∈joinBits _ _ ↔ _
    conv_lhs=>rw [←physical_name z]
    exact join_own ..
  simp only [same,assignment,ScanTests.Group.assignment,subset,Finset.mem_filter,Finset.mem_univ,true_and,Bool.decide_coe]

def row (z:Col):Word:=pair z.1.source (tally z.2.val)
theorem qFile:Computes row (fun z=>z.1.q.source):=(copy row).computes.first.first
theorem raw:Computes row (fun z=>z.1.q.p.c.raw):=qFile.first.second.first
theorem id_:N row (fun z=>z.2.val):=(copy row).computes.second
theorem gid:N row (fun z=>(groupOf z).val):=by
  let p:=fun z:Col=>z.1.q.p
  have old:Computes row (fun z=>(p z).input):=qFile.first.second
  let key:=fun z:Col=>finSumFinEquiv (.inl z.2:Fin (p z).c.V⊕Fin (p z).c.F)
  exact group_ row (fun z=>(p z).c.input) key (fun z=>(p z).t) raw id_ (old.then_ ((Base.param 2).reindex p))
def ask (z:Col):Query.At:=⟨z.1.q,groupOf z⟩
theorem ask_:Computes row (Query.src∘ask):=qFile.both gid

theorem flag:Computes row (fun z=>[decide (z.2∈z.1.global)]):=by
  let p:=fun z:Col=>z.1.q.p;let G:=Query.G∘ask
  have timed:=qFile.first.second.then_ ((Base.param 2).reindex p)
  have mask_:=block_file row (fun z=>(p z).c.input) (fun z=>(p z).t) groupOf raw timed gid
  have local_:N row (fun z=>(localID z).val):=all_prefix row (fun z=>(p z).c.V) localMask (fun z=>z.2.val)
    (Input.arg row (fun z=>(p z).c.input) raw 0) id_ mask_
  have highest:=ask_.then_ (Query.group_raw.reindex ask)
  have width:=highest.then_ (ScanTests.Group.height.reindex G)
  have dest:N row (fun z=>z.1.g.val):=(copy row).computes.first.second.first
  have chosen:N row (fun z=>z.1.i.val):=(copy row).computes.first.second.second
  have rep:=minus (ask_.then_ (Query.first.reindex ask)) (const row 1)
  have num:N row (fun z=>(z.1.rank (groupOf z)).val):=by
    apply (chooseN (equals gid dest) chosen rep).congr;intro z
    simp only [decide_eq_true_eq,Fin.val_inj,rank_value];rfl
  have bin:=Words.nat_word row (fun z=>(G z).h) (fun z=>(z.1.rank (groupOf z)).val) (fun z=>(z.1.rank (groupOf z)).isLt) width num
  have word_:Computes row (fun z=>List.ofFn (fun i:Fin (G z).h=>(z.1.rank (groupOf z)).val.testBit i.val)):=
    bin.congr (fun z=>by simp only [Int.cast_natCast,encode_cast,low_digits])
  apply (bit_ row (fun z=>(G z).h) _ localID word_ local_).congr
  exact fun z=>congrArg (fun b=>[b]) (global_bit z)

theorem global_file:Computes source mask:=by
  have src:Computes source (fun a=>a.q.p.c.raw):=(copy source).computes.first.first.second.first
  exact physical_bits source (fun a=>a.q.p.c.V) _ (fun a=>a.q.p.c.variable_pos) (Input.arg source (fun a=>a.q.p.c.input) src 0) flag

theorem used_:Computes source (fun a=>[a.used]):=by
  let g:=fun a:Candidate=>(⟨a.q,a.g⟩:Query.At)
  have top:Computes source (fun a=>a.q.source):=(copy source).computes.first
  have asked:Computes source (Query.src∘g):=top.both (copy source).computes.second.first
  have ans:=asked.then_ (Query.result.reindex g)
  have cur:=FilterRank.bit_ source (fun a=>(a.q.group a.g).total) (fun a=>(a.q.group a.g).eligible) Candidate.i ans.second.second (copy source).computes.second.second
  apply (Loops.choose (top.then_ (Query.ready_.reindex Candidate.q)) cur (constant source [false]).computes).congr
  intro a;dsimp only [used];cases a.q.ready <;>rfl
end Candidate
end Paper7.MainUniform.TupleScan
#print axioms Paper7.MainUniform.TupleScan.Query.winning
#print axioms Paper7.MainUniform.TupleScan.Candidate.global_file
#print axioms Paper7.MainUniform.TupleScan.Candidate.used_
