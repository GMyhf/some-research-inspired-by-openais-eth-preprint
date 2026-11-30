import Paper7.NormalBarrierSparseWalshCITapeGroupDriver

/-! Signed integer addition modulo the actual binary word width. The
same fixed ordinary adder works at every width. Consecutive signed
bucket contributions are aggregated exactly before word encoding. -/
noncomputable section
namespace Paper7.NormalBarrier.SparseWalshCI.SignedGroup
open NativeDfsControl NativeDfsControl.Files CircuitLanguages CircuitLanguages.Preparation ReductionLanguages MainUniform NativeBinary
open TapeGroup (Op Row State)
abbrev Entry:=Word×ℤ
def word (w:ℕ) (z:ℤ):=encode w (z:FinitePrecision.Word w)
def wire (w:ℕ) (r:Entry):Row:=(r.1,word w r.2)

theorem adder : ∃a:Op,TapeGroup.ordinary a ∧ ∀w z u,a (word w z) (word w u)=word w (z+u) := by
  let src:=fun p:ℕ×(ℤ×ℤ)=>Files.pair (word p.1 p.2.1) (word p.1 p.2.2)
  have left:Words.Out src Prod.fst (fun p=>p.2.1):=(copy src).computes.first
  have right:Words.Out src Prod.fst (fun p=>p.2.2):=(copy src).computes.second
  have add_:=Words.arithmetic src Prod.fst _ _ .add left right
  obtain ⟨f,real,ok⟩:=ShortFiles.extension add_
  exact ⟨fun a b=>f (Files.pair a b),real.reindex TapeGroup.bytes,fun w z u=>ok (w,z,u)⟩

def plus:Op:=Classical.choose adder
theorem runs:TapeGroup.ordinary plus:=(Classical.choose_spec adder).1
theorem add (w:ℕ) (a b:ℤ):plus (word w a) (word w b)=word w (a+b):=(Classical.choose_spec adder).2 w a b

def enter (w:ℕ):Option Entry→State
  | none=>TapeGroup.initial
  | some r=>⟨true,wire w r⟩
def update (c:Option Entry) (r:Entry):Entry:=match c with
  | none=>r
  | some s=>if s.1=r.1 then (r.1,s.2+r.2) else r
def flush (c:Option Entry) (r:Entry):List Entry:=c.toList.filter (fun s=>s.1≠r.1)
def sums (c:Option Entry):List Entry→List Entry
  | []=>c.toList
  | r::rs=>flush c r++sums (some (update c r)) rs
theorem update_key (c:Option Entry) (r:Entry):(update c r).1=r.1:=by
  cases c with | none=>rfl | some s=>by_cases h:s.1=r.1 <;>simp [update,h]
theorem next_eq (w:ℕ) (c:Option Entry) (r:Entry):
    TapeGroup.next_ plus (enter w c) (wire w r)=enter w (some (update c r)) := by
  cases c with
  | none=>rfl
  | some s=>by_cases eq_:s.1=r.1 <;>simp [TapeGroup.next_,TapeGroup.sameKey,enter,wire,update,eq_,add]

theorem exact_ (w:ℕ) (c:Option Entry) (rs:List Entry):
    TapeGroup.bins plus (enter w c) (rs.map (wire w))=(sums c rs).map (wire w) := by
  induction rs generalizing c with
  | nil=>cases c <;>rfl
  | cons r rs ih=>
    simp only [List.map_cons,TapeGroup.bins,next_eq,ih,sums,List.map_append]
    congr 1
    cases c with
    | none=>rfl
    | some s=>by_cases eq_:s.1=r.1 <;>simp [TapeGroup.sameKey,enter,wire,flush,eq_]

def room (w k:ℕ):=4*k+2*w+10
def Fits (c:Option Entry) (k:ℕ):Prop:=∀s∈c.toList,s.1.length≤k
theorem row_size (w:ℕ) (r:Entry):(TapeGroup.bytes (wire w r)).length=2*r.1.length+w+1:=by
  simp only [TapeGroup.bytes,wire,NativeDfsLeaf.Product.pair_size,word,encode_length]
theorem state_size (w k:ℕ) (c:Option Entry) (fit:Fits c k):
    (TapeGroup.data_ (enter w c)).length≤room w k ∧ (TapeGroup.finish (enter w c)).length≤room w k := by
  cases c with
  | none=>change 4≤room w k ∧ 0≤_;dsimp [room];omega
  | some s=>
    have small:=fit s (by simp)
    simp only [enter,TapeGroup.data_,NativeDfsLeaf.Product.pair_size,List.length_singleton,row_size,TapeGroup.finish,
      if_true,Scratch.Map.record,List.length_append,Scratch.Map.pairs_size,room]
    omega

theorem bounded (w k:ℕ) (c:Option Entry) (rs:List Entry)
    (initial:Fits c k) (small:∀r∈rs,r.1.length≤k):
    TapeFold.sizes (TapeGroup.spec plus) (room w k) (enter w c) (rs.map (wire w)) ∧
      (TapeGroup.finish (TapeFold.process (TapeGroup.spec plus) (enter w c) (rs.map (wire w))).1).length≤room w k := by
  obtain ⟨st,closing⟩:=state_size w k c initial
  induction rs generalizing c with
  | nil=>exact ⟨st,closing⟩
  | cons r rs ih=>
    have rk:=small r (by simp)
    let d:=some (update c r)
    have next_:Fits d k:=by intro s h;change s∈[update c r] at h;rw [List.mem_singleton.mp h,update_key];exact rk
    have stay:=state_size w k d next_
    obtain ⟨rest,final_⟩:=ih d next_ (fun q h=>small q (List.mem_cons_of_mem _ h)) stay.1 stay.2
    have emit:(TapeGroup.write_ (enter w c) (wire w r)).length≤room w k:=by
      unfold TapeGroup.write_;split
      · exact Nat.zero_le _
      · exact closing
    have fit:(TapeGroup.bytes (wire w r)).length≤room w k:=by rw [row_size];dsimp [room];omega
    change (_ ∧ _ ∧ _ ∧ TapeFold.sizes _ _ (TapeGroup.next_ plus (enter w c) (wire w r)) _) ∧
      (TapeGroup.finish (TapeFold.process _ (TapeGroup.next_ plus (enter w c) (wire w r)) _).1).length≤_
    rw [next_eq];exact ⟨⟨st,fit,emit,rest⟩,final_⟩

theorem physical : ∃D:Decider,∃o:Fin D.k,∃A e:ℕ,∀(w k:ℕ) (rs:List Entry),
    (∀r∈rs,r.1.length≤k)→
    let x:=RecordScan.file (TapeGroup.data_ TapeGroup.initial) ((rs.map (wire w)).map TapeGroup.bytes)
    let y:=Scratch.Map.records (((sums none rs).map (wire w)).map TapeGroup.bytes)
    ∃t≤(x.length+y.length+4)*(A*(room w k+1)^e),FileCall.Returns D o (Fields.word x) (Fields.word y) t t := by
  obtain ⟨D,o,A,e,run⟩:=TapeGroup.physical plus runs
  refine ⟨D,o,A,e,?_⟩;intro w k rs small
  obtain ⟨fit,final_⟩:=bounded w k none rs (by intro s h;contradiction) small
  have r:=run (room w k) (rs.map (wire w)) fit final_
  have ok:=exact_ w none rs
  change TapeGroup.bins plus TapeGroup.initial (rs.map (wire w))=_ at ok
  simpa only [ok] using r

end Paper7.NormalBarrier.SparseWalshCI.SignedGroup
#print axioms Paper7.NormalBarrier.SparseWalshCI.SignedGroup.physical

