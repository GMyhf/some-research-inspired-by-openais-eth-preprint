import SharpFlowerCompactResource
import SharpFlowerCanonicalStreamExact

set_option autoImplicit false
noncomputable section
namespace ETHSharpOuter.SparseDfs.Flower
open Paper7 Paper7.NativeDfsControl Paper7.NativeDfsControl.Files
open Paper7.CircuitLanguages Paper7.CircuitLanguages.Preparation Paper7.ReductionLanguages
open Paper7.WordSimulation.MultiTape CounterCode.Stmt.Emitter

private theorem pair_length (x y : Word) : (pair x y).length=2*x.length+y.length+1 := by
  change (Fields.unary x.length++(x++y)).length=_
  rw [List.length_append,List.length_append,ResidueSegments.unary_length]
  omega

/-- Actual serialized leaf request of the outer streaming selector.
No decoded assignment, formula or exact count is carried. -/
structure LeafDecode (k : ℕ) where
  vars : ℕ
  M : ℕ
  bitmap : List Bool
  exact : bitmap.length=(2*vars+1)^k

namespace LeafDecode
variable {k : ℕ}

def header (x : LeafDecode k) : Word := pair (tally x.vars) (tally x.M)
def input (x : LeafDecode k) : Word := pair x.header x.bitmap
def request (x : LeafDecode k) : ReverseBitmap k := ⟨2*x.vars,x.bitmap,x.exact⟩
def bare (x : LeafDecode k) : Word := pair (tally x.vars) x.request.output

private theorem load (k : ℕ) : Prints (LeafDecode.input (k:=k)) (fun x=>x.request.compact) := by
  let s := LeafDecode.input (k:=k)
  have n : Prints s (fun x=>tally x.vars) := (fst_ _ _).first
  have two : Prints s (fun x=>tally (2*x.vars)) := by
    apply (Files.term s (by decide : 1≤252) (fun x (_ : Fin 1)=>x.vars)
      (fun _=>n) ((Term.var 0).plus (.var 0))).congr
    intro x
    simp [Term.plus,Term.eval,Bin.eval,Nat.two_mul]
  exact two.both (snd_ _ _)

private theorem result (k : ℕ) :
    Prints (fun x : LeafDecode k=>pair x.request.output x.input) bare := by
  let s := fun x : LeafDecode k=>pair x.request.output x.input
  have r : Prints s (fun x=>x.request.output) := fst_ _ _
  have old : Prints s input := snd_ _ _
  exact old.first.first.both r

/-- Bounded actual binary leaf request to declared-size/normalized
literal-mask records. This is an adapter to the raw formula ABI,
not a claim about native contraction or downstream greedy preparation. -/
theorem exists_poly (k : ℕ) :
    Nonempty (PolyRoutine (LeafDecode k) LeafDecode.input LeafDecode.bare) := by
  obtain ⟨R⟩:=ReverseBitmap.compact_poly k
  let s := ResourcePoly.times (.constant 4) .len
  let r := ResourcePoly.times (.times (.constant 4) s) (.plus s (.constant 1))
  have q (x : LeafDecode k) : x.request.compact.length+1≤s.eval (x.input.length+1) := by
    change x.request.compact.length+1≤4*(x.input.length+1)
    simp only [request,input,header,ReverseBitmap.compact,pair_length,tally,List.length_replicate]
    omega
  have r₀ (x : LeafDecode k) : x.request.output.length≤x.request.rawRows.src.length := by
    change (records x.request.rawRows.normal).length≤(records x.request.rawRows.raw).length
    rw [records_len,records_len]
    exact Nat.mul_le_mul_right _ x.request.rawRows.normal_len_le
  have a (x : LeafDecode k) : x.request.output.length≤r.eval (x.input.length+1) := by
    have z := q x
    have succ := Nat.add_le_add_right z 1
    apply ((r₀ x).trans (x.request.raw_size.trans x.request.size_budget)).trans
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ z) succ
  exact PolyRoutine.of_callback (load k) (result k) (R.reindex request) s r q a
end LeafDecode

namespace CanonicalStreamExact
variable {k : ℕ}
def Legal.leafDecode (x : Legal (k:=k)) : LeafDecode k :=
  ⟨x.vars,x.M,x.canonical.vector,x.canonical.len⟩

theorem Legal.leafDecode_form (x : Legal (k:=k)) :
    relabelRows x.leafDecode.request.rawRows.normal=x.form := by
  ext C
  let s := C.map (actualLitEquiv x.vars).symm.toEmbedding
  have r : transportClause (actualLitEquiv x.vars) s=C := clause_roundtrip C
  rw [←r]
  have e := (x.canonical.compact_roundtrip x.wide x.reduced).2 s
  exact (relabel_mem _ s).trans (e.trans (relabel_mem _ s).symm)

end CanonicalStreamExact

#print axioms LeafDecode.exists_poly
#print axioms CanonicalStreamExact.Legal.leafDecode_form
end ETHSharpOuter.SparseDfs.Flower
