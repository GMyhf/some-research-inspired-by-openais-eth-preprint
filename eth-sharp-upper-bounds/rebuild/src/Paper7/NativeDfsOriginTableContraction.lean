import Paper7.NativeDfsOriginTableOrder
import Paper7.NativeDfsOriginContraction

/-! The physical ordered-table postprocessor returns every basis
coordinate of the same original graph contraction. The premises on
row words retain exactly the original point-dependent precision. -/
noncomputable section
namespace Paper7.NativeDfsOrigin.Table
open NativeNetwork NativePackets NativeMesh NativeCauchy NativeBudget NativeShadow TruncatedProbeMenu
open NativeBinary FinitePrecision PermissionCoordinateInput NativeDfsControl
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open scoped BigOperators

variable {A S R:Type} [CommRing A] [CommRing S] [CommRing R] [Algebra ℚ R] [Algebra Base A]
  {N:Net A} (D:Order S A R) (G:Frozen S N)

def originalParent (p C:ℕ) (hp:0<p):Parent:=⟨wires G.F.P,G.a,G.u,p,C,hp⟩

abbrev Coordinates (p C:ℕ):=(i:Row G.a G.u (wires G.F.P))→Fin C→FinitePrecision.Word (p+extra (wires G.F.P) i.1)

def originalValues (p C:ℕ) (hp:0<p) (xs:Coordinates G p C):Values (originalParent G p C hp):=
  fun i k=>if hk:k<C then xs i ⟨k,hk⟩ else 0

def originalProblem (p C:ℕ) (hp:0<p) (xs:Coordinates G p C):Problem:=
  ⟨originalParent G p C hp,ordered (originalParent G p C hp) (originalValues G p C hp xs)⟩

def contractionWords (b:Module.Basis (Fin C) Base A) (p:ℕ):List Bool:=
  words p C (fun k=>if hk:k<C then reduce p (b.repr (contraction N) ⟨k,hk⟩) else 0)

theorem original_output (inj:Function.Injective D.embed)
    (comm:D.embed.comp (algebraMap Base A)=(algebraMap ℚ R).comp rationalMap)
    (b:Module.Basis (Fin C) Base A) (p:ℕ) (hp:0<p) (xs:Coordinates G p C)
    (got:∀i j,xs i j=reduce (p+extra (wires G.F.P) i.1) (b.repr (chartEntry G i) j)):
    (originalProblem G p C hp xs).output=contractionWords (N:=N) b p:=by
  classical
  let q:=originalParent G p C hp
  let x:=originalValues G p C hp xs
  let B:=rowWidth G.a G.u (wires G.F.P)
  have coordinate (j:Fin C):
      publicShift p B ((originalProblem G p C hp xs).accumulator j.val)=reduce p (b.repr (contraction N) j):=by
    have sum_: (originalProblem G p C hp xs).accumulator j.val=
        ∑i:Row G.a G.u (wires G.F.P),multiplier B p (numerator i) (denominator i)*
          ((xs i j).val:FinitePrecision.Word (B+p)):=by
      have value:=original_sum q x j.val
      dsimp only [q,x,originalValues,originalParent] at value
      simpa only [dif_pos j.isLt] using value
    rw [sum_]
    exact (original_coordinate D G inj comm b j p (fun i=>xs i j) (fun i=>got i j)).2
  change words p C (fun i=>publicShift p B ((originalProblem G p C hp xs).accumulator i))=_
  unfold contractionWords words
  apply List.flatMap_congr
  intro j hj
  have small:j<C:=List.mem_range.mp hj
  dsimp only
  rw [dif_pos small]
  exact congrArg (NativeBinary.encode p) (coordinate ⟨j,small⟩)

theorem original_file (inj:Function.Injective D.embed)
    (comm:D.embed.comp (algebraMap Base A)=(algebraMap ℚ R).comp rationalMap)
    (b:Module.Basis (Fin C) Base A):
    ∃Z:Decider,∃o:Fin Z.k,∃K e:ℕ,∀(p:ℕ) (hp:0<p) (xs:Coordinates G p C),
    (∀i j,xs i j=reduce (p+extra (wires G.F.P) i.1) (b.repr (chartEntry G i) j))→
    let input:=(originalProblem G p C hp xs).source
    let P:=K*(input.length+1)^e
    ∃u≤P,FileCall.Returns Z o (Fields.word input) (Fields.word (contractionWords (N:=N) b p)) u P:=by
  obtain ⟨Z,o,K,e,run_⟩:=Problem.ordinary
  refine ⟨Z,o,K,e,?_⟩
  intro p hp xs got
  have result:=run_ (originalProblem G p C hp xs)
  rw [original_output D G inj comm b p hp xs got] at result
  exact result

end Paper7.NativeDfsOrigin.Table
#print axioms Paper7.NativeDfsOrigin.Table.original_file
