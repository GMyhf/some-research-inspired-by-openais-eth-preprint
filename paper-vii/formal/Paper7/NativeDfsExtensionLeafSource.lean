import Paper7.NativeDfsExtensionLeafMasks

/-! The stopped-node and private-owner folds have the same physical source.
It contains the caller's context, the working field header, and the true
numbers of factors and bits to visit. -/
noncomputable section
namespace Paper7.NativeDfsExtension.Leaf.Bare
open NativeDfsControl NativeDfsControl.Files NativeBinary
open CircuitLanguages CircuitLanguages.Preparation FiniteControl ReductionLanguages
attribute [local irreducible] Prints

structure Problem where
  context_ : List Bool
  s : Use
  N : ℕ
  E : ℕ

def Problem.source (a : Problem) :=
  pair a.context_ (pair (head a.s) (pair (tally a.N) (tally a.E)))

theorem initialized : Prints Problem.source (fun a=>MaskSum.state a.context_ a.s a.N (NativeDfsLeaf.MaskFile.mask a.E 0) 0) := by
  have all_ := copy Problem.source
  have hdr : Prints Problem.source (fun a=>head a.s) := all_.second.first
  have mask_ : Prints Problem.source (fun a=>NativeDfsLeaf.MaskFile.mask a.E 0) := by
    apply (all_.second.second.second.then_ (substitute _ (fun _=>[false]))).congr
    intro a
    rw [←List.map_eq_flatMap,List.map_const',NativeDfsLeaf.MaskFile.mask,low_zero]
    simp only [tally,List.length_replicate]
  have one : Prints Problem.source (fun a=>block a.s 1) :=
    hdr.then_ ((constant_register true).reindex Problem.s)
  have zero : Prints Problem.source (fun a=>block a.s 0) :=
    hdr.then_ ((constant_register false).reindex Problem.s)
  exact (all_.first.both (all_.second.second.first.both (hdr.both one))).both (mask_.both zero)

theorem source_extent (a : Problem) :
    a.context_.length+(head a.s).length+a.N+a.E≤a.source.length := by
  simp only [Problem.source,Product.pair_size,tally,List.length_replicate];omega

theorem header_extent (s : Use) : s.w+s.field.e≤(head s).length := by
  simp only [head,Use.source,Product.pair_size,tally,List.length_replicate,BinaryProfile.bytes,List.length_ofFn,Profile.e]
  omega

theorem scale_cost (a : Problem) : MaskSum.scale a.context_ a.s a.N a.E≤100*(a.source.length+1)^3 := by
  let n := a.source.length
  let p := n+1
  have total := source_extent a
  change _≤n at total
  have hdr := header_extent a.s
  have e : a.s.field.e≤p := by unfold p;omega
  have w : a.s.w≤p := by unfold p;omega
  have prod_ : cells a.s≤p*p := Nat.mul_le_mul e w
  have q : p*p≤p^3 := by
    rw [←pow_two];exact Nat.pow_le_pow_right (by unfold p;omega) (by decide)
  have q' : p≤p^3 := Nat.le_self_pow (by decide:3≠0) _
  change a.context_.length+(head a.s).length+a.N+cells a.s+1+a.E≤100*p^3
  have np : n≤p := Nat.le_succ _
  omega

end Paper7.NativeDfsExtension.Leaf.Bare
