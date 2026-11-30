import Paper7.AlgebraPermissionExposedNativeQueries

/-! The numerical filling variable in each signed singleton is the
same numerical component whose two endpoints occur in the printed
seat table. The bijection uses true old and vacant source order. -/
namespace Paper7.PermissionExposedSeatNames
open DefinitionalCNF CNFCloning PermissionIndexedFile PermissionExposedNativeSlots PermissionExposedNamedFile
  PermissionExposedGeometry PermissionBarePortNumber PermissionBareSegmentAddress ExposureSeats
  PermissionExposedNativeHost PermissionExposedSampleSizes
open scoped Classical
abbrev Pins (K F:ℕ):=(Fin K×Fin 3)⊕(Fin F×Fin 2)
def serial (K F:ℕ):Pins K F≃Fin (K*3+F*2):=(Equiv.sumCongr finProdFinEquiv finProdFinEquiv).trans finSumFinEquiv
theorem component (K F:ℕ) (u:Pins K F) (side:Bool):
    (enumerated K F (.inr (u,side))).val=2*(K+(serial K F u).val)+side.toNat:=by
  cases side
  · change 0+2*(K+(serial K F u).val)=2*(K+(serial K F u).val)+0;omega
  · change 1+2*(K+(serial K F u).val)=2*(K+(serial K F u).val)+1;omega

variable {n:ℕ} (G:CNF (Fin n)) (small:∀x,Fintype.card (Fiber G x)≤3) (three:∀c∈G,c.length≤3)
local notation "K" => PermissionDiagonalOrder.total G
noncomputable def sourcePins:Pins K (holes G)≃Units (geo G small three).slot:=
  Equiv.sumCongr ((old G).prodCongr (Equiv.refl _)) ((unused G small three).prodCongr (Equiv.refl _))
include small three in
theorem count:K*3+holes G*2=fillers G:=by
  have e: Fintype.card (Pins K (holes G))=fillers G:=(Fintype.card_congr (sourcePins G small three)).trans (physical G _)
  simpa only [Pins,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin] using e
noncomputable def pointer:Pins K (holes G)≃Fin (fillers G):=
  (serial K (holes G)).trans (finCongr (count G small three))

theorem same_component (u:Pins K (holes G)) (side:Bool):
    let j:=pointer G small three u
    (padded G (fillers G))[G.length+j.val]'(by rw [(PermissionExposedNamedFile.size ..).1];omega)=[(Fin.natAdd n j,true)] ∧
      address G small three (2*(K+j.val)+side.toNat)=addr (positions (geo G small three).slot (geo G small three).good
        (.inr (sourcePins G small three u,side))):=by
  dsimp only
  refine ⟨PermissionExposedNamedFile.pointer G _,?_⟩
  have id_:2*(K+(pointer G small three u).val)+side.toNat=(enumerated K (holes G) (.inr (u,side))).val:=
    (component K (holes G) u side).symm
  rw [id_];exact named G small three (.inr (u,side))

theorem old_component (i:Fin K) (side:Bool):address G small three (2*i.val+side.toNat)=
    addr (positions (geo G small three).slot (geo G small three).good (.inl (old G i,side))):=by
  have id_:2*i.val+side.toNat=(enumerated K (holes G) (.inl (i,side))).val:=(printed K (holes G) (.old side) i).symm
  rw [id_];exact named G small three (.inl (i,side))

theorem original_clause (i:Fin G.length) (u:ℕ):
    (padded G u)[i.val]'(by rw [(PermissionExposedNamedFile.size ..).1];omega)=
      (G[i.val]).map (fun p=>(Fin.castAdd u p.1,p.2)):=by
  unfold padded
  have bound:i.val<(rename (Fin.castAdd u) G).length:=by simpa only [rename,List.length_map] using i.isLt
  rw [List.getElem_append_left bound];simp only [rename,List.getElem_map]

#print axioms same_component
#print axioms old_component
end Paper7.PermissionExposedSeatNames
