import ClauseVertexNumbers

namespace SharpETH.GeneralSender.ClauseBank
open ETHSharpOuter.BinaryCode ETHSharpOuter.BinaryCodeParams ETHSharpOuter.BinaryTanner
open ETHSharpOuter.BinaryWalsh
open ETHSharpOuter.ETHSharpWalsh.Cayley ETHSharpOuter.ETHSharpWalsh.WalshExistence

theorem cubeNumber_injective (r : Nat) : Function.Injective (@cubeNumber r) := by
  intro a b hab
  funext i
  apply bitF2.symm.injective
  rw [←cubeNumber_bit a i, ←cubeNumber_bit b i, hab]

theorem shortened_vertex_number (m B : Nat) (hm : 0<m) (hb : 0<B) (i : Fin m) :
    cubeNumber (embedColumns m B hm hb i).1 = i.val/degree m B := by
  exact edge_vertex_number _ _ (Fin.castLEEmb (graph_edge_lower hm hb) i)

theorem numbered_left_coefficient (m B : Nat) (hm : 0<m) (hb : 0<B)
    (sh : Fin (degree m B) → Cube (dimension m B))
    (Q : ETHSharpOuter.BinaryLocal.Matrix (localRows m B) (degree m B))
    (v : Cube (dimension m B)) (r : Fin (localRows m B)) (i : Fin m) :
    let port := (embedColumns m B hm hb i).2
    selectedChecks m B hm hb sh Q (.inl (v,r)) i =
      (decide (i.val/degree m B=cubeNumber v) && Q r port) := by
  dsimp only
  rw [selected_left_coefficient,←shortened_vertex_number m B hm hb i]
  congr 1
  exact decide_eq_decide.mpr (cubeNumber_injective _).eq_iff.symm

theorem numbered_right_coefficient (m B : Nat) (hm : 0<m) (hb : 0<B)
    (sh : Fin (degree m B) → Cube (dimension m B))
    (Q : ETHSharpOuter.BinaryLocal.Matrix (localRows m B) (degree m B))
    (v : Cube (dimension m B)) (r : Fin (localRows m B)) (i : Fin m) :
    let port := (embedColumns m B hm hb i).2
    selectedChecks m B hm hb sh Q (.inr (v,r)) i =
      (decide ((i.val/degree m B ^^^ cubeNumber (sh port))=cubeNumber v) && Q r port) := by
  dsimp only
  rw [selected_right_coefficient,←shortened_vertex_number m B hm hb i,←cubeNumber_xor]
  congr 1
  exact decide_eq_decide.mpr (cubeNumber_injective _).eq_iff.symm

#print axioms shortened_vertex_number
#print axioms numbered_left_coefficient
#print axioms numbered_right_coefficient
end SharpETH.GeneralSender.ClauseBank

