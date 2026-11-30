import BinarySelectedInterface

namespace SharpETH.GeneralSender.ClauseBank
open ETHSharpOuter.BinaryCode ETHSharpOuter.BinaryCodeParams ETHSharpOuter.BinaryTanner
open ETHSharpOuter.ETHSharpWalsh.Cayley ETHSharpOuter.ETHSharpWalsh.WalshExistence

theorem selected_left_coefficient (m B : Nat) (hm : 0<m) (hb : 0<B)
    (sh : Fin (degree m B) → Cube (dimension m B))
    (Q : ETHSharpOuter.BinaryLocal.Matrix (localRows m B) (degree m B))
    (v : Cube (dimension m B)) (r : Fin (localRows m B)) (i : Fin m) :
    let e := embedColumns m B hm hb i
    selectedChecks m B hm hb sh Q (.inl (v,r)) i =
      (decide (e.1=v) && Q r e.2) := rfl

theorem selected_right_coefficient (m B : Nat) (hm : 0<m) (hb : 0<B)
    (sh : Fin (degree m B) → Cube (dimension m B))
    (Q : ETHSharpOuter.BinaryLocal.Matrix (localRows m B) (degree m B))
    (v : Cube (dimension m B)) (r : Fin (localRows m B)) (i : Fin m) :
    let e := embedColumns m B hm hb i
    selectedChecks m B hm hb sh Q (.inr (v,r)) i =
      (decide (e.1+sh e.2=v) && Q r e.2) := rfl

theorem edge_port_number (r D : Nat) (i : Fin (2^r*D)) :
    (edgeEquiv r D i).2.val = i.val%D := rfl

theorem shortened_port_number (m B : Nat) (hm : 0<m) (hB : 0<B) (i : Fin m) :
    (embedColumns m B hm hB i).2.val = i.val % degree m B := rfl

#print axioms edge_port_number
#print axioms shortened_port_number
#print axioms selected_left_coefficient
#print axioms selected_right_coefficient
end SharpETH.GeneralSender.ClauseBank

