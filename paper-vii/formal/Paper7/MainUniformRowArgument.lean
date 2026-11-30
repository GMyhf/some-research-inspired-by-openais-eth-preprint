import Paper7.MainUniformPhysicalOriginal
import Paper7.MainUniformHermiteTopology
import Paper7.MainScalarGroups
import Paper7.MainUniformRaster

/-! The scalar row-argument DAG sums the printed coefficients on the
actual constant or correction mask, according to the requested order.
Its intermediate outputs are indexed gates with explicit predecessors. -/
noncomputable section
namespace Paper7.MainUniform.RowArgument
open Scope NativeDfsControl NativeDfsControl.Files NativeBinary Numbers MainLayout PhysicalChart Polynomial
open NativeHermiteMachine.Coefficients
open scoped Polynomial BigOperators

structure Query where
  c : Scope.Bounded
  lo : ℕ
  k : ℕ
  node : Fin c.Q
  j : ℕ
  i : Fin c.I
  U : Finset (Fin c.V)
  T : Finset (Fin c.V)
  interval : lo+k≤c.Q

namespace Query
def entry (p:Query) (v:Fin p.c.V):Physical.Query:=⟨p.c,p.lo,p.k,p.node,p.j,p.i,v,p.interval⟩
def dims (p:Query):Fin 5→ℕ:=![p.lo,p.k,p.node.val+1,p.j,p.i.val]
def mask {n:ℕ} (s:Finset (Fin n)):Word:=List.ofFn (fun v:Fin n=>decide (v∈s))
def file (p:Query):Word:=pair p.c.raw (pair (tuple p.dims) (pair (mask p.U) (mask p.T)))
def enabled (p:Query) (v:Fin p.c.V):Bool:=if p.j=0 then decide (v∈p.U) else decide (v∈p.T)
def W (p:Query):ℕ:=Walk.precision p.c.Q
def B (p:Query):ℕ:=Nat.clog 2 (p.c.V+2)
def id_ (p:Query) (n:ℕ):Fin p.c.V:=⟨n%p.c.V,Nat.mod_lt _ p.c.variable_pos⟩
def actual (p:Query) (v:Fin p.c.V):ℚ:=if p.enabled v then (p.entry v).fraction else 0
def coeff_ (p:Query) (v:Fin p.c.V):Dag.Atom:=
  let a:=p.entry v
  .literal (encode p.W (a.numerator:FinitePrecision.Word p.W)) (encode p.W (a.denominator:FinitePrecision.Word p.W))
def zero (p:Query):Dag.Atom:=.literal (encode p.W 0) (encode p.W 1)
def scalar (p:Query) (v:Fin p.c.V):Dag.Atom:=if p.enabled v then p.coeff_ v else p.zero
def seed (p:Query):Dag.Row:=⟨false,p.zero,p.zero⟩
def add (p:Query) (j:ℕ):Dag.Row:=⟨false,.gate j,p.scalar (p.id_ j)⟩
def rows (p:Query) (n:ℕ):List Dag.Row:=p.seed::(List.range n).map p.add
def payload (p:Query):Word:=(p.rows p.c.V).flatMap (Dag.Row.bytes p.B)
def header (p:Query):Word:=tuple (k:=4) ![0,p.c.V+1,p.B,p.W]
def output (p:Query):Word:=pair p.header p.payload

theorem halves (p:Query) (v:Fin p.c.V):let a:=p.entry v
    Dag.signed p.W (encode p.W (a.numerator:FinitePrecision.Word p.W))=a.numRead ∧
    Dag.signed p.W (encode p.W (a.denominator:FinitePrecision.Word p.W))=a.denRead:=by
  let a:=p.entry v
  have l:(encode p.W (a.numerator:FinitePrecision.Word p.W)).length=p.W:=encode_length _
  change _=readSigned p.W ((encode p.W _++encode p.W _).take p.W) ∧ _=readSigned p.W ((encode p.W _++encode p.W _).drop p.W)
  rw [List.take_left' l,List.drop_left' l];exact ⟨rfl,rfl⟩

theorem value_zero {A:Type} [CommRing A] [Algebra ℚ A] (p:Query) (x m:ℕ→A):p.zero.value p.W x m=0:=by
  have z:Dag.signed p.W (encode p.W 0)=0:=by
    have ok:=read_word p.W (0:ℤ) (by simp)
    simpa only [Int.cast_zero] using ok
  simp [zero,Dag.Atom.value,z]
theorem legal_zero (p:Query) (i:ℕ):p.zero.legal p.W 0 i:=by
  have h:2≤p.W:=Nat.le_add_left _ _
  have bound:=Nat.pow_le_pow_right (by decide:0<2) h
  have ok:=read_word p.W (1:ℤ) (by norm_num at bound ⊢;omega)
  change readSigned p.W (encode p.W 1)≠0
  simp only [Int.cast_one] at ok;rw [ok];decide
theorem value_scalar {A:Type} [CommRing A] [Algebra ℚ A] (p:Query) (v:Fin p.c.V) (x m:ℕ→A):
    (p.scalar v).value p.W x m=algebraMap ℚ A (p.actual v):=by
  unfold scalar actual;split
  · change algebraMap ℚ A ((Dag.signed _ _:ℚ)/(Dag.signed _ _:ℚ))=_
    rw [(p.halves v).1,(p.halves v).2];rfl
  · rw [value_zero,map_zero]

theorem fits_scalar (p:Query) (v:Fin p.c.V):(p.scalar v).fits p.B p.W:=by
  unfold scalar;split <;>exact ⟨encode_length _,encode_length _⟩
theorem legal_scalar (p:Query) (v:Fin p.c.V) (j:ℕ):(p.scalar v).legal p.W 0 j:=by
  unfold scalar;split
  · change Dag.signed p.W (encode p.W _)≠0;rw [(p.halves v).2];exact (p.entry v).exact_value.1.ne'
  · exact p.legal_zero j

theorem next (p:Query) (j:ℕ):p.rows (j+1)=p.rows j++[p.add j]:=by simp only [rows,List.range_succ,List.map_append,List.map_singleton,List.cons_append]
theorem length_rows (p:Query) (j:ℕ):(p.rows j).length=j+1:=by simp [rows]
theorem checked (p:Query) (j:ℕ) (within:j≤p.c.V):Dag.Checked p.B p.W 0 0 (p.rows j):=by
  induction j with
  | zero=>have fit:p.zero.fits p.B p.W:=⟨encode_length _,encode_length _⟩
          exact ⟨fit,fit,p.legal_zero 0,p.legal_zero 0,trivial⟩
  | succ j ih=>
    rw [next];apply (ih (by omega)).append
    rw [Nat.zero_add,length_rows]
    have pw:p.c.V+2≤2^p.B:=Nat.le_pow_clog (by decide) _
    exact ⟨show j<2^p.B by omega,p.fits_scalar _,show j<j+1 by omega,p.legal_scalar _ _,trivial⟩
theorem parsed (p:Query):Dag.readRows p.B p.W (p.c.V+1) p.payload=some (p.rows p.c.V,[]):=by
  simpa only [length_rows,List.append_nil,payload] using Dag.parsed (p.rows p.c.V) p.B p.W [] (p.checked _ le_rfl).fits

theorem executed {A:Type} [CommRing A] [Algebra ℚ A] (p:Query) (x m:ℕ→A) (n:ℕ):
    Dag.run p.W x 0 (p.rows n) m n=algebraMap ℚ A (∑j∈Finset.range n,p.actual (p.id_ j)):=by
  induction n with
  | zero=>
    change Function.update m 0 (p.seed.value p.W x m) 0=_
    rw [Function.update_self];simp [seed,Dag.Row.value,value_zero]
  | succ n ih=>
    rw [next,Dag.run_append,length_rows,Nat.zero_add]
    let b:=Dag.run p.W x 0 (p.rows n) m
    change Function.update b (n+1) ((p.add n).value p.W x b) (n+1)=_
    rw [Function.update_self]
    change b n+(p.scalar (p.id_ n)).value p.W x b=_
    rw [value_scalar,Finset.sum_range_succ,map_add]
    exact congrArg (·+_) ih

def target (p:Query):ℚ[X]:=
  (∑v∈p.U,C ((p.entry v).rowPolynomial.eval ((p.node.val+1:ℕ):ℚ)))+
    ∑v∈p.T,(taylor ((p.node.val+1:ℕ):ℚ) (p.entry v).rowPolynomial).divX*X
theorem matches_arg (p:Query):(∑v:Fin p.c.V,p.actual v)=p.target.coeff p.j:=by
  simp only [target,coeff_add,finset_sum_coeff]
  have a (v:Fin p.c.V):p.actual v=
      (if v∈p.U then (C ((p.entry v).rowPolynomial.eval ((p.node.val+1:ℕ):ℚ))).coeff p.j else 0)+
      (if v∈p.T then ((taylor ((p.node.val+1:ℕ):ℚ) (p.entry v).rowPolynomial).divX*X).coeff p.j else 0):=by
    obtain ⟨left,right⟩:=(p.entry v).pieces
    change (C ((p.entry v).rowPolynomial.eval ((p.node.val+1:ℕ):ℚ))).coeff p.j=_ at left
    change ((taylor ((p.node.val+1:ℕ):ℚ) (p.entry v).rowPolynomial).divX*X).coeff p.j=_ at right
    rw [left,right];by_cases hj:p.j=0 <;>simp [actual,enabled,entry,hj]
  simp_rw [a];simp [Finset.sum_add_distrib]

end Query
end Paper7.MainUniform.RowArgument
#print axioms Paper7.MainUniform.RowArgument.Query.matches_arg
#print axioms Paper7.MainUniform.RowArgument.Query.executed
