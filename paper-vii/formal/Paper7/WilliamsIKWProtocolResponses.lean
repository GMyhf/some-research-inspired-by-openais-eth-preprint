import Paper7.WilliamsIKWProtocolWordBits
import Paper7.WilliamsIKWTranscriptBoards
import Paper7.WilliamsIKWTranscriptProof

/-! A single honest C1 response board for every possible prefix, grid
node and output bit. The request on its free pins is generated from
the Boolean-round count, a bit ordinal, and the actual integer prefix
file. The fixed prefix contains the true signed CNF, horizon and width. -/
noncomputable section
namespace Paper7.WilliamsIKW.SumCheck.Responses
open NativeDfsControl NativeDfsControl.Files NativeValueOracle MainUniform MainUniform.Numbers MainUniform.SumDispatch
open CircuitLanguages CircuitEncoding ReductionLanguages WilliamsHierarchy
def arity (R M : ℕ) := 2*R+4*M+2*R*M+4
def ask (R M k b : ℕ) (pre : List ℤ) :=
  Transcript.packed (arity R M) (tally k) (Files.pair (tally b) (Sample.bytes M pre))

structure Argument (R M : ℕ) where
  k : ℕ
  pre : List ℤ
  total : pre.length+k=R
  b : Fin M
namespace Argument
theorem length_ (q:Argument R M) : (ask R M q.k q.b.val q.pre).length=arity R M := by
  apply Transcript.packed_length
  simp only [Transcript.weight,arity,NativeDfsLeaf.Product.pair_size,tally,List.length_replicate,Sample.size]
  have pre : q.pre.length≤R := (Nat.le_add_right q.pre.length q.k).trans_eq q.total
  have terms := Nat.mul_le_mul_right M pre
  have top:=q.b.isLt
  have whole:=q.total
  nlinarith only [terms,top,whole,Nat.zero_le q.pre.length,Nat.zero_le q.k]
def pins (q:Argument R M) (j:Fin (arity R M)) := (ask R M q.k q.b.val q.pre).get (j.cast q.length_.symm)
theorem spelled (q:Argument R M) : List.ofFn q.pins=ask R M q.k q.b.val q.pre := by
  apply List.ext_getElem (by rw [List.length_ofFn,q.length_]);intro i hi hj;rw [List.getElem_ofFn];rfl
end Argument
structure Base where
  q : CNFPad.Job
  R : ℕ
  M : ℕ
  positive : 0<M
  bounded : q.n≤(CNFPad.raw q).length
  room : q.n≤R
def header (b : Base) : Files.Word := Files.pair (CNFPad.raw b.q) (Files.pair (tally b.M) (Files.pair (tally b.R) []))
abbrev Question := (p:Base)×Argument p.R p.M
def query (a:Question) := header a.1++List.ofFn a.2.pins
def probe (a:Question) : Sample.Instance := ⟨a.1.q,a.1.M,a.1.positive,a.2.k,a.2.pre,a.1.bounded,a.1.room.trans_eq a.2.total.symm⟩
theorem fields (a:Question) : query a=Files.pair (CNFPad.raw a.1.q) (Files.pair (tally a.1.M)
    (Files.pair (tally a.1.R) (ask a.1.R a.1.M a.2.k a.2.b.val a.2.pre))) := by
  rw [query,a.2.spelled];simp [header,Files.pair,Relativized.Counter.Tagged.pairWord,List.append_assoc]
theorem source_ : Computes query (Sample.Instance.file∘probe) ∧ N query (fun a=>a.2.b.val) := by
  have parsed := (copy query).computes.congr fields
  let body:=fun a:Question=>ask a.1.R a.1.M a.2.k a.2.b.val a.2.pre
  have rest : Computes query body := parsed.second.second.second
  have first : N query (fun a=>a.2.k) := (rest.then_ (Transcript.left_file.reindex body)).congr (fun a=>(Transcript.views ..).1)
  have tail_ : Computes query (fun a=>Files.pair (tally a.2.b.val) (Sample.bytes a.1.M a.2.pre)) :=
    (rest.then_ (Transcript.right_file.reindex body)).congr (fun a=>(Transcript.views ..).2)
  exact ⟨first.both (parsed.second.first.both (parsed.first.both tail_.second)),tail_.first⟩

theorem honest_board (collapse : smallCircuits) : ∃P : WilliamsIKW.Polynomial, ∀p : Base, ∃C : Circuit (Fin (arity p.R p.M)),
    C.gates≤P.at_ ((header p).length+arity p.R p.M) ∧ ∀a:Argument p.R p.M,
      C.eval a.pins=WordBits.digit p.M (total (Compact.expr p.q) a.pre a.k) a.b := by
  have room (a:Question) : (probe a).k≤(query a).length+1 := by
    have h:=a.2.total
    simp only [query,header,NativeDfsLeaf.Product.pair_size,tally,List.length_replicate,List.length_nil,List.length_append,
      List.length_ofFn] ;change a.2.k≤_;omega
  obtain ⟨L,ne,law⟩:=WordBits.language probe (fun a=>a.2.b) source_.1 source_.2 room
  obtain ⟨P,board⟩:=Transcript.small_prefix collapse L (ne_nexp L ne)
  refine ⟨P,?_⟩;intro p
  obtain ⟨C,price,correct⟩:=board (header p) (arity p.R p.M)
  exact ⟨C,price,fun a=>Bool.eq_iff_iff.mpr ((correct a.pins).trans (law ⟨p,a⟩))⟩
end Paper7.WilliamsIKW.SumCheck.Responses
#print axioms Paper7.WilliamsIKW.SumCheck.Responses.honest_board
