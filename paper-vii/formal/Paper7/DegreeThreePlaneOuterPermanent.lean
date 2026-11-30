import Paper7.DegreeThreePlaneOuterInstalled
import Paper7.DegreeThreePlaneOuterClauseRoutes

/-! Every real vertex, including all forty interior vertices of every
exchange, appears at the endpoint of an actual segment in the sheet. -/
namespace Paper7.DegreeThreeHamiltonian.PlaneDrawing.OuterSkeleton.Atlas
open Mesh Mesh.Outer
variable {n m:ℕ} (T:ExactTable n m) (live:T.Live)
private theorem clause_src:∀j:Fin 12,∃e:Fin 51,Clause.Figure.segments.src e=Clause.Figure.node (.inl (Clause.Figure.base j)):=by decide
private theorem half_src:∀(t:Fin 3) (r:Fin 4),∃e:Fin 51,Clause.Figure.segments.src e=Clause.Figure.node (.inl (Clause.Figure.half t r)):=by decide
private def insideNumber (v:Fin 40):Fin 80:=⟨16+v.val,by omega⟩
set_option maxRecDepth 16000 in
private theorem inside_src:∀v:Fin 40,∃e:Fin 92,SwapTile.segments.src e=insideNumber v:=by decide

private theorem at_source (a:Address T) (perm:¬a.temporary):∃e:Primitive T,e.src=assign T live a:=by
  rcases a with v|⟨b,i,r⟩|⟨c,v⟩|⟨_,_,_⟩
  · rcases v with ⟨v,j⟩|(⟨c,j⟩|j)
    · fin_cases j
      · exact ⟨.var (top T live v) 1,rfl⟩
      · exact ⟨.var (bottom T live v) 2,rfl⟩
    · obtain ⟨e,h⟩:=clause_src j
      exact ⟨.clause c e,(congrArg (rclause T c) h).trans (clause_base T live c j)⟩
    · fin_cases j
      · exact ⟨.high 2,rfl⟩
      · exact ⟨.high 3,rfl⟩
      · exact ⟨.high 4,rfl⟩
  · cases b with
    | false=>
      fin_cases r
      · exact ⟨.var i 5,rfl⟩
      · exact ⟨.var i 11,rfl⟩
      · exact ⟨.var i 8,rfl⟩
      · exact ⟨.var i 13,rfl⟩
    | true=>
      obtain ⟨e,h⟩:=half_src (occurrence T i).2 r
      exact ⟨.clause (occurrence T i).1 e,(congrArg (rclause T (occurrence T i).1) h).trans (clause_half T i r)⟩
  · obtain ⟨e,h⟩:=inside_src v
    refine ⟨.swap c e,(congrArg (swapAt T c _ (room T c)) h).trans ?_⟩
    rw [swapAt,dif_neg (show ¬(insideNumber v).val<16 by change ¬16+v.val<16;omega)]
    exact congrArg (fun w=>Atom.mid (Mid.cell c w)) (Fin.ext (show 16+v.val-16=v.val by omega))
  · exact False.elim (perm trivial)

theorem visible (a:Address T) (perm:¬a.temporary):(Frame.sheet T).mesh.vertex (position T (assign T live a)):=by
  obtain ⟨e,at_⟩:=at_source T live a perm
  obtain ⟨i,hs,_⟩:=physical T e
  rw [at_] at hs
  exact hs ▸ ((Frame.sheet T).mesh.endpoints i).1
end Paper7.DegreeThreeHamiltonian.PlaneDrawing.OuterSkeleton.Atlas
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.OuterSkeleton.Atlas.visible
