import Paper7.WilliamsHierarchyMachine
import Paper7.MainUniformCnfSource
import Paper7.MainUniformMeasurementEncoding
import Paper7.AlgebraBridgeOrdinaryFinite

/-! One variable-length file contains the complete nondeterministic
machine description. The universal transition reader searches its
actual table using the current register and both bits under every head. -/
noncomputable section
namespace Paper7.WilliamsHierarchy
open WordSimulation.MultiTape CircuitRace MainUniform MainUniform.Numbers MainUniform.SumDispatch MainUniform.Labels
open NativeDfsControl NativeDfsControl.Files

theorem records_words (f:Fin k→Word):Records.serial (List.ofFn f)=words f:=by
  induction k with|zero=>rfl|succ k ih=>rw [List.ofFn_succ,Records.cons,words,ih]
theorem words_injective {k:ℕ}:Function.Injective (words (n:=k)):=by
  induction k with
  | zero=>intro f g _;funext i;exact Fin.elim0 i
  | succ k ih=>
    intro f g same;obtain ⟨first,rest⟩:=PermissionBridgeOrdinary.pair_injective same
    have tail:=ih rest;funext i;exact Fin.cases first (fun j=>congrFun tail j) i
def signature (v:Query q k 2→Bool):Word:=pair (List.ofFn (fun i=>v (.inl i)))
  (words (fun j=>cell (ofGlyph (fun b=>v (.inr (j,b))))))
theorem signature_injective {q k:ℕ}:Function.Injective (signature (q:=q) (k:=k)):=by
  intro v w same;obtain ⟨first,rest⟩:=PermissionBridgeOrdinary.pair_injective same
  have reg:=List.ofFn_injective first;have tapes:=words_injective rest
  funext a;rcases a with i|⟨i,b⟩
  · exact congrFun reg i
  · have e:=congrFun tapes i
    change [v (.inr (i,1)),v (.inr (i,0))]=[w (.inr (i,1)),w (.inr (i,0))] at e
    simp only [List.cons.injEq,and_true] at e;fin_cases b;exact e.2;exact e.1
theorem code_inverse (r:Fin (2^(q+k*2))):code (decodeKey r)=r:=by
  have e:(decodeKey r) ∘ (queryCode q k 2).symm=WordSimulation.bits (BitVec.ofFin r):=by
    funext i;simp only [decodeKey,Function.comp_apply,Equiv.apply_symm_apply];rfl
  unfold code;rw [e,WordSimulation.bitWord_bits,BitVec.toFin_ofFin]
theorem signature_eq (a:Fin (2^(q+k*2))) (v:Query q k 2→Bool):
    signature (decodeKey a)=signature v ↔ a=code v:=by
  constructor
  · exact fun h=>(code_inverse a).symm.trans (congrArg code (signature_injective h))
  · rintro rfl;rw [decode_code]

def actionWord (a:Action q k 2):Word:=pair (List.ofFn a.register)
  (words (fun i=>pair (cell (ofGlyph (a.write i))) (tally (a.move i).val)))
def instruction:Option (Action q k 2)→Word
  | none=>pair [false] []
  | some a=>pair [true] (actionWord a)
namespace Program
def total (p:Program):ℕ:=2^(p.D.q+p.D.k*2)
def fields (p:Program):Fin 4→ℕ:=![p.D.q,p.D.k,p.total,p.D.accept.val]
def record (p:Program) (i:Fin p.total):Word:=pair (signature (decodeKey i))
  (pair (instruction (p.row i false)) (instruction (p.row i true)))
def file (p:Program):Word:=pair (tuple p.fields) (pair (List.ofFn p.D.control) (Records.serial (List.ofFn p.record)))
theorem field (i:Fin 4):N file (fun p=>p.fields i):=(copy file).computes.first.then_ (tuple_field _ i).computes
end Program
structure Tick where
  p : Program
  s : Configuration p.D.q p.D.k
  choice : Bool
namespace Tick
def file (x:Tick):Word:=pair x.p.file (pair x.s.file [x.choice])
def count (x:Tick):=x.p.D.k
def size (x:Tick):=x.p.total
def index (x:Tick):Fin x.size:=code x.s.query
def action (x:Tick):=x.p.row x.index x.choice
theorem description:Computes file (Program.file∘Tick.p):=(copy file).computes.first
theorem snapshot:Computes file (fun x=>x.s.file):=(copy file).computes.second.first
theorem flag:Computes file (fun x=>[x.choice]):=(copy file).computes.second.second
theorem count_:N file count:=description.then_ ((Program.field 1).reindex Tick.p)
theorem size_:N file size:=description.then_ ((Program.field 2).reindex Tick.p)
abbrev Media:=Item count
def media:=key file (n:=count)
theorem tape_:Computes media (fun x:Media=>(x.1.s.tapes x.2).file):=by
  have h:Computes media (fun x:Media=>Records.serial (List.ofFn (fun i=>(x.1.s.tapes i).file))):=by
    apply ((copy media).computes.first.then_ (snapshot.reindex Sigma.fst)).second.congr;intro x;exact (records_words _).symm
  exact ClausePrefix.Raw.getFin (fun x:Media=>fun i=>(x.1.s.tapes i).file) Sigma.snd h (copy media).computes.second
theorem key_:Computes file (fun x=>signature x.s.query):=by
  have one:=tape_.then_ (Tape.now_file.computes.reindex (fun z:Media=>z.1.s.tapes z.2))
  have table:=Records.table file count (fun x i=>cell (x.s.tapes i).now) count_ one
  apply (snapshot.first.both table).congr;intro x;rw [records_words];rfl
abbrev Lines:=Item size
def line:=key file (n:=size)
theorem entry:Computes line (fun z:Lines=>z.1.p.record z.2):=
  ClausePrefix.Raw.getFin (fun z:Lines=>z.1.p.record) Sigma.snd
    ((copy line).computes.first.then_ (description.reindex Sigma.fst)).second.second (copy line).computes.second
theorem index_:N file (fun x=>x.index.val):=by
  let term:=fun (x:Tick) (i:Fin x.size)=>if signature (decodeKey i)=signature x.s.query then i.val else 0
  have reset:=((copy line).computes.first.then_ (key_.reindex Sigma.fst))
  have test:=MeasurementVector.equal_ entry.first reset
  have row:N line (fun z:Lines=>term z.1 z.2):=by
    apply (chooseN test (copy line).computes.second (const line 0)).congr;intro z;simp only [term,decide_eq_true_eq,Function.comp_apply]
  apply (sumFin file size term (fun _=>Nat.two_pow_pos _) size_ row).congr
  intro x;apply congrArg tally;simp only [term,signature_eq];simp [index]
theorem selection:Computes file (fun x=>instruction x.action):=by
  have r:Computes file (fun x=>x.p.record x.index):=
    ClausePrefix.Raw.getFin (fun x:Tick=>x.p.record) index description.second.second index_
  apply (Loops.choose flag r.second.second r.second.first).congr;intro x;cases h:x.choice <;>simp [action,h]
end Tick
end Paper7.WilliamsHierarchy
#print axioms Paper7.WilliamsHierarchy.Tick.index_
#print axioms Paper7.WilliamsHierarchy.Tick.selection
