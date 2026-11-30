import Paper7.NormalBarrierSparseWalshCITapeLabeledBank
import Paper7.NormalBarrierSparseWalshCITapeSignedResize

/-! A typed view of every coefficient record actually emitted by the
labeled machine. The underlying value is the finite binary word on
the tape, and its signed interpretation is characteristic-independent. -/
noncomputable section
namespace Paper7.NormalBarrier.SparseWalshCI.RawJobs
open NativeDfsControl NativeDfsControl.Files NativeBinary CircuitLanguages CircuitLanguages.Preparation
open QuadraticVerifier QuotientRecovery TraceSlices FastWalsh WalshTape Condenser Storage TapeSeed

structure Raw (t:ℕ) where
  p:Origin
  channel:ℕ
  index:ℕ
  val:FinitePrecision.Word (p.B t+1)
def Raw.file {t:ℕ} (r:Raw t):=FieldScan.code ⟨r.p.source,r.p.B t,r.channel,r.index,encode _ r.val⟩
def Raw.weight {t:ℕ} (r:Raw t):ℤ:=r.val.valMinAbs
theorem weight_valid {t:ℕ} (r:Raw t):((r.weight:ℤ):FinitePrecision.Word (r.p.B t+1)).valMinAbs=r.weight:=by
  dsimp only [Raw.weight];rw [ZMod.coe_valMinAbs]
def zrow (h:X B→Bool):List (FinitePrecision.Word (B+1)) := (cube B).map (fun a=>(coefficient (indicator h) a:FinitePrecision.Word (B+1)))
def values (p:Origin) (t:ℕ):List (List (FinitePrecision.Word (p.B t+1))) :=
  (TapeMeasure.channels (2^(p.degree t)) p.v).map (fun z=>zrow (fun a=>extended (predicate p.c) (matrixAddress (p.lib t)[z.1.val] z.2 a)))
theorem encoded (p:Origin) (t:ℕ):(values p t).map (List.map (encode (p.B t+1)))=p.rawFields t := by
  simp only [values,Origin.rawFields,zrow,fieldsOf,List.map_map,Function.comp_def,SignedGroup.word];rfl
def row {t:ℕ} (p:Origin) (ch i:ℕ):List (FinitePrecision.Word (p.B t+1))→List (Raw t)
  | []=>[]
  | v::vs=>⟨p,ch,i,v⟩::row p ch (i+1) vs
def all_ {t:ℕ} (p:Origin) (ch:ℕ):List (List (FinitePrecision.Word (p.B t+1)))→List (Raw t)
  | []=>[]
  | a::as=>row p ch 0 a++all_ p (ch+1) as
def jobs (p:Origin) (t:ℕ):=all_ p 0 (values p t)
theorem row_file {t:ℕ} (p:Origin) (ch i:ℕ) (vs:List (FinitePrecision.Word (p.B t+1))):
    (row p ch i vs).map Raw.file=FieldScan.addressed p.source (p.B t) ch i (vs.map (encode _)) := by
  induction vs generalizing i with | nil=>rfl | cons a vs ih=>simp only [row,List.map_cons,FieldScan.addressed,ih,Raw.file]
theorem all_file {t:ℕ} (p:Origin) (ch:ℕ) (vs:List (List (FinitePrecision.Word (p.B t+1)))):
    (all_ p ch vs).map Raw.file=FieldScan.data p.source (p.B t) ch (vs.map (List.map (encode _))) := by
  induction vs generalizing ch with | nil=>rfl | cons a vs ih=>simp only [all_,List.map_cons,List.map_append,row_file,ih,FieldScan.data]
theorem job_source (p:Origin) (t:ℕ):Scratch.Map.records ((jobs p t).map Raw.file)=p.labeled t:=by
  rw [jobs,all_file,encoded];rfl

theorem row_mem {t:ℕ} (p:Origin) (ch i:ℕ) (vs:List (FinitePrecision.Word (p.B t+1))) (a:Raw t) (mem:a∈row p ch i vs):
    a.p=p ∧ a.channel=ch ∧ i≤a.index ∧ a.index < i + vs.length := by
  induction vs generalizing i with
  | nil=>contradiction
  | cons x xs ih=>
    rcases List.mem_cons.mp mem with eq_|tail
    · subst a;simp
    · obtain ⟨op,c,j,k⟩:=ih (i+1) tail;exact ⟨op,c,by omega,by simp only [List.length_cons];omega⟩
theorem all_mem {t:ℕ} (p:Origin) (ch:ℕ) (vs:List (List (FinitePrecision.Word (p.B t+1)))) (a:Raw t) (mem:a∈all_ p ch vs):
    a.p=p ∧ ch≤a.channel ∧ a.channel<ch+vs.length := by
  induction vs generalizing ch with
  | nil=>contradiction
  | cons s xs ih=>
    rcases List.mem_append.mp mem with front|tail
    · obtain ⟨op,c,_,_⟩:=row_mem p ch 0 s a front;exact ⟨op,c.ge,by simp [c]⟩
    · obtain ⟨op,c,k⟩:=ih (ch+1) tail;exact ⟨op,by omega,by simp only [List.length_cons];omega⟩
theorem members (p:Origin) (t:ℕ) (a:Raw t) (mem:a∈jobs p t):
    a.p=p ∧ a.channel<2^(p.degree t)*(p.v+1) := by
  obtain ⟨op,_,c⟩:=all_mem p 0 (values p t) a mem
  exact ⟨op,by simpa only [values,List.length_map,TapeMeasure.channel_length,zero_add] using c⟩

theorem nonempty (p:Origin) (t:ℕ):jobs p t≠[] := by
  have row_nonempty (ch i:ℕ) (xs:List (FinitePrecision.Word (p.B t+1))) (h:xs≠[]):row p ch i xs≠[]:=by
    cases xs with | nil=>contradiction | cons x xs=>simp [row]
  have channels:(values p t).length=2^(p.degree t)*(p.v+1):=by simp [values,TapeMeasure.channel_length]
  have first (x:List (FinitePrecision.Word (p.B t+1))) (h:x∈values p t):x.length=2^(p.B t):=by
    obtain ⟨_,_,rfl⟩:=List.mem_map.mp h;simp only [zrow,List.length_map,cube_size]
  cases e:values p t with
  | nil=>rw [e] at channels;simp at channels
  | cons x xs=>
    have fit:=first x (e ▸ List.mem_cons_self)
    have not_:x≠[]:=fun h=>by rw [h] at fit;have pos:=Nat.two_pow_pos (p.B t);simp only [List.length_nil] at fit;omega
    change all_ p 0 (values p t)≠[];rw [e,all_];exact fun h=>row_nonempty 0 0 x not_ (List.append_eq_nil_iff.mp h).1

end Paper7.NormalBarrier.SparseWalshCI.RawJobs
#print axioms Paper7.NormalBarrier.SparseWalshCI.RawJobs.job_source
#print axioms Paper7.NormalBarrier.SparseWalshCI.RawJobs.members

