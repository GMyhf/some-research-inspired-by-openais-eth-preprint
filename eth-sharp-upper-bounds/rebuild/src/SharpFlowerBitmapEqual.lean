import SharpFlowerNormalizedPackets

namespace ETHSharpOuter.SparseDfs.Flower
open Paper7 Paper7.NativeDfsControl.Files
open Paper7.NativeDfsLeaf.MaskFile (choose)

theorem actual_mask_equality : Prints Row.input (fun r=>[decide (r.H=r.C)]) := by
  let s := Row.input
  let rev (r : Row) : Row := ⟨r.n,r.C,r.H⟩
  have swap : Prints s (fun r=>(rev r).input) := (snd_ _ _).both (fst_ _ _)
  have t := swap.then_ (actual_subset.reindex rev)
  apply (choose actual_subset t (constant s [false])).congr
  intro r
  by_cases a:r.H⊆r.C
  · by_cases b:r.C⊆r.H
    · have e : r.H=r.C := Finset.Subset.antisymm a b
      simp [rev,e]
    · have e : r.H≠r.C := fun e=>b (e ▸ Finset.Subset.refl _)
      simp [a,rev,b,e]
  · have e : r.H≠r.C := fun e=>a (e ▸ Finset.Subset.refl _)
    simp [a,e]

structure BitmapPair (k : ℕ) where
  code : HeartRequest
  C : Finset (Fin code.slots)
  fit : code.code<(code.slots+1)^k

def BitmapPair.input {k : ℕ} (x : BitmapPair k) : Word :=
  pair x.code.input (bits x.C)

/-- Measured ordinary membership of a radix lane in a single-clause
bitmap. Every equivalent code is true; no first-representative test is
present. The comparison reads the actual source clause mask. -/
theorem actual_one_row_bitmap (k : ℕ) :
    Prints (BitmapPair.input (k:=k)) (fun x=>[decide (heart k x.code=x.C)]) := by
  let s := BitmapPair.input (k:=k)
  have p : Prints s (fun x=>x.code.input) := fst_ _ _
  have q : Prints s (fun x=>bits x.C) := snd_ _ _
  have h := p.then_ ((actual_heart_mask k).reindex BitmapPair.code)
  exact (h.both q).then_ (actual_mask_equality.reindex (fun x : BitmapPair k=>
    ⟨x.code.slots,heart k x.code,x.C⟩))

#print axioms actual_one_row_bitmap
end ETHSharpOuter.SparseDfs.Flower

