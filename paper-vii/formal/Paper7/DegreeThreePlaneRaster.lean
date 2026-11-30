import Paper7.DegreeThreePlaneStraight

/-! A finite segment raster certifies a polygonal graph drawing with
private bends. Injectivity checks prevent shared bends, overlapping
consecutive pieces or isolated vertices on a segment. -/
namespace Paper7.DegreeThreeHamiltonian.PlaneDrawing
variable {V E:Type} {n m:ℕ}
def raster (G:Graph V E) (b:E→ℕ) (H:Graph (Fin n) (Fin m)) (p:Fin n→Point)
    (nodes:Node V b↪Fin n) (lines:Arc b↪Fin m)
    (src:∀i,H.src (lines i)=nodes (start G b i)) (dst:∀i,H.dst (lines i)=nodes (stop G b i))
    (pinj:Function.Injective p) (unequal:∀e,H.src e≠H.dst e)
    (clear:∀e v,boxed (p (H.src e)) (p (H.dst e)) (p v)→atEdge H e v)
    (safe:∀e f,e≠f→simpleGuard H p e f):Drawing G:=by
  apply checked G b (p∘nodes) (pinj.comp nodes.injective)
  · intro i eq;apply unequal (lines i);rw [src,dst,eq]
  · intro i v h;have hit:=clear (lines i) (nodes v) (by rw [src,dst];exact h)
    rcases hit with eq|eq
    · exact .inl (nodes.injective (eq.trans (src i)))
    · exact .inr (nodes.injective (eq.trans (dst i)))
  · intro i j ne
    have h:=safe (lines i) (lines j) (fun eq=>ne (lines.injective eq))
    unfold simpleGuard at h
    simp only [atEdge,src,dst] at h
    rcases h with empty|⟨ends,box⟩|⟨ends,box⟩
    · exact .inl empty
    · exact .inr (.inl ⟨ends.imp (fun eq=>nodes.injective eq) (fun eq=>nodes.injective eq),box⟩)
    · exact .inr (.inr ⟨ends.imp (fun eq=>nodes.injective eq) (fun eq=>nodes.injective eq),box⟩)
end Paper7.DegreeThreeHamiltonian.PlaneDrawing
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.raster
