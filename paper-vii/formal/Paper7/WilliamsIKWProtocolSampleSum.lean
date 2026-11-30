import Paper7.WilliamsIKWProtocolSampleMemory
import Paper7.WilliamsIKWProtocolExponential

/-! A padded ordinary machine enumerates every Boolean completion, evaluates
the original signed occurrence file on the prefix and that completion, and
adds the resulting integer words. Only the short request determines the
answer. -/
noncomputable section
namespace Paper7.WilliamsIKW.SumCheck.Sample
open NativeDfsControl NativeDfsControl.Files NativeValueOracle MainUniform MainUniform.Numbers MainUniform.SumDispatch
open NativeBinary CircuitLanguages ReductionLanguages
structure Instance where
  q : CNFPad.Job
  W : ℕ
  positive : 0<W
  k : ℕ
  pre : List ℤ
  bounded : q.n≤(CNFPad.raw q).length
  room : q.n≤pre.length+k
namespace Instance
def file (p : Instance) : Files.Word := Files.pair (tally p.k)
  (Files.pair (tally p.W) (Files.pair (CNFPad.raw p.q) (bytes p.W p.pre)))
def table (p : Instance) := Exponential.padded file k p
def count (p : Instance) := 2^p.k
abbrev Row:=(p:Instance)×Fin p.count
def src : Row→Files.Word := key table
def suffix_ (r:Row) := CircuitEncoding.Code.field r.1.k r.2.val
def vector (r:Row) := r.1.pre++(suffix_ r).map bit
def point (r:Row) : Compact.Point := ⟨r.1.q,r.1.W,r.1.positive,leading (vector r) r.1.q.n⟩
theorem point_room (r:Row) : r.1.q.n≤(vector r).length := by
  simpa only [vector,suffix_,List.length_append,List.length_map,CircuitEncoding.Code.field_length] using r.1.room
theorem dim : N table W := (copy table).computes.second.second.first
theorem vars : N table (fun p=>p.q.n) := by
  let s:=table
  have raw : Computes s (CNFPad.raw∘q) := (copy s).computes.second.second.second.first
  have digits := Capped.totalize (raw.then_ (CNFPad.variables_binary.computes.reindex q))
  let f:=fun p:Instance=>CircuitEncoding.Code.field p.q.b p.q.n
  have index (p:Instance):BinaryIndex.value (f p)=p.q.n :=
    BinaryIndex.field_val _ _ ((Nat.le_add_right _ _).trans_lt (CNFPad.old_range p.q))
  apply (CNFPad.bounded_number s f (fun p=>(CNFPad.raw p.q).length) digits (Capped.totalize raw).length_
    (fun p=>(index p).le.trans p.bounded)).computes.congr
  exact fun p=>congrArg tally (index p)
theorem vector_file : Computes src (fun r=>bytes r.1.W (vector r)) := by
  let raw:Computes src (table∘Sigma.fst):=(copy src).computes.first
  have W_ := raw.then_ (dim.reindex Sigma.fst)
  have steps : N src (fun r=>r.1.k) := raw.second.first
  have bin : Computes src suffix_ := WilliamsTableau.Fields.unary (fun r:Row=>r.2.isLt) steps (copy src).computes.second
  have suffixBytes := binary (fun r:Row=>FiniteThreshold.digits r.1.k r.2.val) W_ steps (fun r=>r.1.positive) bin
  have front : Computes src (fun r=>bytes r.1.W r.1.pre) := raw.second.second.second.second
  apply (front.append suffixBytes).congr
  intro r; exact (List.flatMap_append ..).symm

theorem point_file : Computes src (Compact.Point.file∘point) := by
  have old:Computes src (table∘Sigma.fst):=(copy src).computes.first
  have W_:=old.then_ (dim.reindex Sigma.fst)
  have num:=old.then_ (vars.reindex Sigma.fst)
  have raw:Computes src (fun r=>CNFPad.raw r.1.q) := old.second.second.second.first
  have data_:= (WilliamsLex.split_file (mul num W_) vector_file).first
  have words : Computes src (Compact.Point.bank∘point) := data_.congr (fun r=>cut (vector r) r.1.q.n r.1.W (point_room r))
  exact W_.both (raw.both words)
theorem evaluated : Words.Out table W (fun p=>total (Compact.expr p.q) p.pre p.k) := by
  have point_:=point_file.then_ (Compact.Point.evaluated.reindex point)
  have actual_ : Words.Out src (W∘Sigma.fst) (fun r=>atBits (Compact.expr r.1.q) r.1.pre (suffix_ r)) := by
    apply point_.congr;intro r
    exact congrArg (fun z:ℤ=>encode r.1.W (z:FinitePrecision.Word r.1.W)) (point_eq r.1.q (vector r))
  have all_ := Words.Fold.apply_ table W count (fun p i=>atBits (Compact.expr p.q) p.pre (CircuitEncoding.Code.field p.k i.val))
    false (fun p=>p.positive) (fun p=>Nat.two_pow_pos p.k) dim (copy table).computes.first actual_
  apply all_.congr; intro p
  exact congrArg (fun z:ℤ=>encode p.W (z:FinitePrecision.Word p.W)) (indexed p.k (atBits (Compact.expr p.q) p.pre)).symm
end Instance
end Paper7.WilliamsIKW.SumCheck.Sample
#print axioms Paper7.WilliamsIKW.SumCheck.Sample.Instance.evaluated
