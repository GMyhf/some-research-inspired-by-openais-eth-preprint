import Paper7.WordMultiTapeRelation

/-! A fixed ordinary machine's full Boolean tableau has one explicit
polynomial gate bound in its real input-support width and time. -/
namespace Paper7.WordSimulation.MultiTape

def tableauConstant (q k B : ℕ):=2+5*k*B+transitionPrice q k B+15*(q+2*k+2*k*B)

theorem tableau_polynomial (M : Machine q k B) (S : Start m L q k B) (T : ℕ) :
    (tableau M S T).gates≤tableauConstant q k B*(L+T+1)^3 := by
  let s:=L+T+1
  have positive : 1≤s:=by dsimp [s];omega
  have ws : windowSize L T≤2*s:=by dsimp [windowSize,s];omega
  have clock : T≤s:=by dsimp [s];omega
  have s2 : s≤s^2:=by nlinarith only [positive]
  have two : 2≤2*s^3:=by have h:=Nat.pow_le_pow_left positive 3;omega
  have columns : q+(k*windowSize L T+(k*windowSize L T)*B)≤(q+2*k+2*k*B)*s:=by
    calc
      _≤q*s+(k*(2*s)+(k*(2*s))*B):=by gcongr;exact Nat.le_mul_of_pos_right q (by omega)
      _=(q+2*k+2*k*B)*s:=by ring
  have scan : windowSize L T*2+1≤5*s:=by omega
  have update : 6*windowSize L T+3≤15*s:=by omega
  have transition : transitionPrice q k B≤transitionPrice q k B*s^2:=by
    exact Nat.le_mul_of_pos_right _ (by positivity)
  have step : stepPrice q k B (windowSize L T)≤(5*k*B+transitionPrice q k B+15*(q+2*k+2*k*B))*s^2:=by
    unfold stepPrice
    calc
      _≤(k*B)*(5*s)+transitionPrice q k B+((q+2*k+2*k*B)*s)*(15*s):=by gcongr
      _≤(k*B)*(5*s^2)+transitionPrice q k B*s^2+((q+2*k+2*k*B)*s)*(15*s):=by gcongr
      _=_:=by ring
  calc
    _≤2+T*stepPrice q k B (windowSize L T):=tableau_price ..
    _≤2*s^3+s*((5*k*B+transitionPrice q k B+15*(q+2*k+2*k*B))*s^2):=by gcongr
    _=tableauConstant q k B*(L+T+1)^3:=by dsimp [tableauConstant,s];ring

#print axioms tableau_polynomial
end Paper7.WordSimulation.MultiTape
