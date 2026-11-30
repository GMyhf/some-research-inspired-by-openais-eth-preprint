import Paper7.WilliamsIKWCapacity

noncomputable section
namespace Paper7.WilliamsIKW.Rates
open Generator ReductionLanguages WilliamsHierarchy WilliamsCertificate
def gateBill (p:WilliamsHierarchy.Program) (A:ℕ) (S:Shape) (n:ℕ):ℕ:=
  let q:=Q p A S n
  S.rounds.at_ n*(q+1)*(11*(2*q)^k S)+S.boardSize.at_ (n+q)
def inputBill (p:WilliamsHierarchy.Program) (A:ℕ) (S:Shape) (n:ℕ):ℕ:=
  let r:=S.rounds.at_ n
  m p A n+Q p A S n+r+(r*S.rootBound.at_ n+1)+gateBill p A S n
theorem bit_power (q:ℕ) (nz:q≠0):2^bits q≤2*q:=by
  unfold bits;rw [pow_succ,Nat.log2_eq_log_two,Nat.mul_comm]
  exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ nz)
theorem gate_fee (p:WilliamsHierarchy.Program) (A:ℕ) (S:Shape) (n:ℕ):
    let q:=Q p A S n
    (S.rounds.at_ n*bits q)*(11*2^(k S*bits q))+S.boardSize.at_ (n+q)≤gateBill p A S n:=by
  dsimp only;let q:=Q p A S n
  have high:bits q≤q+1:=Nat.add_le_add_right (Nat.log2_le_self _) _
  have power:2^(k S*bits q)≤(2*q)^(k S):=by
    rw [Nat.mul_comm,pow_mul];exact Nat.pow_le_pow_left (bit_power q (modulus _).1.ne_zero) _
  exact Nat.add_le_add_right (Nat.mul_le_mul (Nat.mul_le_mul_left _ high) (Nat.mul_le_mul_left _ power)) _
theorem gate_poly (p:WilliamsHierarchy.Program) (A:ℕ) (S:Shape):PolyBound (gateBill p A S):=by
  have q:=q_poly p A S;have r:PolyBound S.rounds.at_:=⟨_,_,fun _=>le_rfl⟩
  have board:PolyBound (fun n=>S.boardSize.at_ (n+Q p A S n)):=field_poly _ (PolyBound.add PolyBound.identity q)
  unfold gateBill
  repeat' first|exact r|exact q|exact board|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
theorem input_poly (p:WilliamsHierarchy.Program) (A:ℕ) (S:Shape):PolyBound (inputBill p A S):=by
  have q:=q_poly p A S;have r:PolyBound S.rounds.at_:=⟨_,_,fun _=>le_rfl⟩
  have d:PolyBound S.rootBound.at_:=⟨_,_,fun _=>le_rfl⟩
  unfold inputBill
  repeat' first|exact m_poly p A|exact q|exact r|exact d|exact gate_poly p A S|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul
theorem fees (collapse:smallCircuits) (p:WilliamsHierarchy.Program) (A:ℕ) (S:Shape):
    ∃K d:ℕ,∀n:ℕ,let q:=Q p A S n;let R:=S.rounds.at_ n;let D:=S.rootBound.at_ n
      letI:Fact q.Prime:=⟨(modulus _).1⟩
      ∀C:CircuitEncoding.Circuit (Fin (Fiber.Width (m p A n) q)),
      C.gates≤gateBill p A S n→∀f:Extension.Table (m p A n),
      (∀u,(NW.allowed C u).card≤D)→f∈Global.candidates (NW.allowed C) R→
      ∃T:CircuitEncoding.Circuit (Fin (m p A n)),T.gates≤K*(n+1)^d ∧ T.eval=f:=by
  obtain ⟨X,e,decoder⟩:=Reconstruction.recovered collapse
  have P:PolyBound (fun n=>X*(inputBill p A S n+1)^e):=
    PolyBound.mul (PolyBound.constant _) (PolyBound.pow (PolyBound.add (input_poly p A S) (PolyBound.constant _)) _)
  obtain ⟨K,d,cost⟩:=P;refine ⟨K,d,?_⟩;intro n
  let q:=Q p A S n;let R:=S.rounds.at_ n;let D:=S.rootBound.at_ n
  letI:Fact q.Prime:=⟨(modulus _).1⟩;dsimp only;intro C cb f cap fits
  have pos:0<m p A n:=by change 0<A*(n+1)+1+(A*(n+1)+2+WilliamsTableau.lanes p);omega
  obtain ⟨T,price,right⟩:=decoder (m p A n) q R D pos (modulus _).1 C f cap (modulus _).2.1 fits
  refine ⟨T,price.trans ((Nat.mul_le_mul_left X (Nat.pow_le_pow_left ?_ e)).trans (cost n)),right⟩
  exact Nat.add_le_add_right (Nat.add_le_add_left cb _) 1
end Paper7.WilliamsIKW.Rates
#print axioms Paper7.WilliamsIKW.Rates.fees
