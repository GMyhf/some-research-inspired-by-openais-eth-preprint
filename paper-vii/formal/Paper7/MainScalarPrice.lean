import Paper7.MainScalarSource

/-! Price every scalar operation in the division-free MAIN leaf graph,
including the individual clause factors, the truncated Taylor coefficient
convolutions, all correction sums, and the final Hermite linear form. -/

namespace Paper7.MainSparse
open scoped BigOperators Polynomial Topology
open MainScalar TreeDescent HomogeneousCompilation FiniteArithmetic MainGroups MainLayout MainVisits
open DefinitionalCNF CNFCloning Filter

variable {V:Type} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
theorem prepared_length (G:Form V) : (prepared G).length≤4*physical G+1 := by
  have lim := (output_size (verifier G).body (verifier G).output).1
  change (three G).length≤3*(verifier G).length+1 at lim
  change (encode (three G)).length≤4*Fintype.card (Clone (three G))+1
  rw [encode_size,clone_card,Fintype.card_sum,Fintype.card_fin]
  omega

theorem positive_corrections (N q:ℕ) : 1≤corrections N q := by
  have h := Finset.single_le_sum (s := Finset.range (min N q+1)) (f := fun j => N.choose j*2^j)
    (fun _ _ => Nat.zero_le _) (a := 0) (Finset.mem_range.mpr (Nat.succ_pos _))
  simpa [corrections] using h

private theorem node_overhead (W r v h:ℕ) (wp:0<W) (rp:0<r) (vp:0<v) (hp:0<h) :
    W*(r*(v*h+1)+1)+3≤6*W*r*v*h := by
  let u := v*h
  let x := r*u
  let z := W*x
  have up : 1≤u := Nat.mul_pos vp hp
  have xp : 1≤x := Nat.mul_pos rp up
  have zp : 1≤z := Nat.mul_pos wp xp
  have b : r*(u+1)+1≤3*x := by
    have debt := Nat.mul_le_mul_left r up
    dsimp [x] at *; nlinarith only [debt,xp]
  have pay := Nat.mul_le_mul_left W b
  change W*(r*(u+1)+1)+3≤_
  apply le_trans _ (show 6*z=6*W*r*v*h by dsimp [z,x,u]; ring).le
  dsimp [z] at *
  nlinarith only [pay,zp]

theorem SourcePlan.scalarNode_bound {G:Form V} (P:SourcePlan G) (t:Fin (schedule (physical G)).Q)
    (rpos:0<(schedule (physical G)).r) (lpos:0<(schedule (physical G)).L) :
    let N := physical G
    let s := schedule N
    let W := (2*((s.r*s.r)^s.Q)+1)^(2*N/(s.r*s.L))
    let v := 2^(2*N/s.r)
    (P.scalarNode t).gates≤2*(s.q+1)^2*corrections N s.q*(6*W*s.r*v)*(100*(N+1)^2) := by
  let N := physical G
  let s := schedule N
  let L := P.P.layout s.lo (s.R-1) t
  let d := 2*N/s.r
  let W := (2*((s.r*s.r)^s.Q)+1)^(2*N/(s.r*s.L))
  let v := 2^d
  let h := d+(prepared G).length*(3*(2*N+4)+3)+2
  have sizes (g:Fin L.ng) : L.size g≤d := (Nat.le_div_iff_mul_le rpos).mpr (by
    change P.P.size t g*s.r≤2*N
    rw [Nat.mul_comm]
    exact P.group_width t g)
  have dim : (∑g,L.count g)≤2*N/(s.r*s.L) := (Nat.le_div_iff_mul_le (Nat.mul_pos rpos lpos)).mpr (P.measure_count t)
  have norm : L.D≤(s.r*s.r)^s.Q := by simpa only [Fintype.card_fin] using (P.P.layout_norm s.lo (s.R-1) t).le
  have words : wordCount L≤W := (Nat.pow_le_pow_left (by omega : 2*L.D+1≤2*(s.r*s.r)^s.Q+1) _).trans
    (Nat.pow_le_pow_right (by omega) dim)
  have small : h≤100*(N+1)^2 := by
    have len := prepared_length G
    have dd : d≤2*N := Nat.div_le_self .. 
    have e := Nat.mul_le_mul_right (3*(2*N+4)+3) len
    change d+(prepared G).length*(3*(2*N+4)+3)+2≤_
    change (prepared G).length*(3*(2*N+4)+3)≤(4*N+1)*(3*(2*N+4)+3) at e
    nlinarith only [dd,e,Nat.zero_le (N^2),Nat.zero_le N]
  let a := P.P.physicalRow (alternator s.lo (s.R-1)) (point s.Q)
  let e := nodeExpr (prepared G) L a (point s.Q t) s.q
  have op := node_ops (prepared G) L a (point s.Q t) s.q 3 d (prepared_width G) sizes
  change e.ops≤corrections N s.q*(wordCount L*(s.r*(v*h+1)+1)+3) at op
  have wh := Nat.mul_le_mul_right (s.r*(v*h+1)+1) words
  have reduce := (Nat.add_le_add_right wh 3).trans (node_overhead W s.r v h (by dsimp [W]; positivity) rpos
    (by dsimp [v]; positivity) (Nat.zero_lt_succ _))
  have cost := (lower_cost s.q e).trans (Nat.mul_le_mul_left _ (op.trans (Nat.mul_le_mul_left _ reduce)))
  apply cost.trans
  calc
    _ = (2*(s.q+1)^2*corrections N s.q*(6*W*s.r*v))*h := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ small

theorem SourcePlan.scalar_bound {G:Form V} (P:SourcePlan G)
    (rpos:0<(schedule (physical G)).r) (lpos:0<(schedule (physical G)).L) (jet:(schedule (physical G)).q≤3*physical G) :
    P.circuit.gates≤10000*(physical G+1)^4*work (physical G) := by
  let N := physical G
  let s := schedule N
  let W := (2*((s.r*s.r)^s.Q)+1)^(2*N/(s.r*s.L))
  let v := 2^(2*N/s.r)
  let K := corrections N s.q
  let U := s.r*K*W*v
  have up : 1≤U := by
    have kp := positive_corrections N s.q
    change 0<s.r*corrections N s.q*W*v
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos rpos kp) (by dsimp [W]; positivity)) (by dsimp [v]; positivity)
  have h := Finset.sum_le_sum (s := Finset.univ) (fun t _ => P.scalarNode_bound t rpos lpos)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  have eq : work N=2*s.Q*U := by dsimp [work,U,W,v,K,s]; ring
  have qfit : s.q+1≤3*(N+1) := by change s.q≤3*N at jet; omega
  have qsq : (s.q+1)^2≤(3*(N+1))^2 := Nat.pow_le_pow_left qfit 2
  have base : 2*(s.q+1)^2*K*(6*W*s.r*v)*(100*(N+1)^2)≤10800*(N+1)^4*U := by
    apply le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 qsq)))) 
    dsimp [U]; ring_nf; omega
  have rest : 2*(s.q+1)≤9200*(N+1)^4*U := by
    have k := Nat.mul_le_mul_left (9200*(N+1)^4) up
    have degree : N+1≤(N+1)^4 := Nat.le_self_pow (by decide) _
    nlinarith only [k,qfit,degree]
  have sumCost := h.trans (Nat.mul_le_mul_left s.Q base)
  change 0+((CircuitFamily.bundle s.Q P.scalarNode).gates+(hermiteExpr s.Q s.q).compile.gates)≤10000*(N+1)^4*work N
  rw [zero_add,CircuitFamily.bundle_cost,Expr.compile_ops,hermiteExpr_ops,eq]
  have rr := Nat.mul_le_mul_left s.Q rest
  nlinarith only [sumCost,rr]

theorem eventual_scalar_bound : ∀ᶠ n:ℕ in atTop,∀(V:Type) [Fintype V] [DecidableEq V] (G:Form V) (P:SourcePlan G),
    n≤physical G → (P.circuit.gates:ℝ)≤20000*(physical G+1:ℝ)^6*
      Real.exp (20000*(physical G:ℝ)*(Nat.clog 2 (Nat.clog 2 (physical G)):ℝ)^2/Real.sqrt (Nat.clog 2 (physical G))) := by
  obtain ⟨cut,run⟩ := eventually_atTop.1 (work_eventually.and ((clog_atTop.eventually (size_tests 1)).and
    (clog_atTop.eventually (eventually_ge_atTop 3))))
  filter_upwards [eventually_ge_atTop cut] with n hn
  intro V _ _ G P gn
  let N := physical G
  let s := schedule N
  obtain ⟨w,⟨v,r2,r32,room,_⟩,hl⟩ := run N (hn.trans gn)
  change 2≤s.r at r2
  change 32≤s.R at r32
  change 6*s.R≤s.Q at room
  change 3≤s.L at hl
  have Qp : 0<s.Q := by omega
  have jet : s.q≤3*N := by
    apply (Nat.div_le_div_right (Nat.mul_le_mul_left (3*N) (by omega : s.R-1≤s.Q))).trans
    exact (Nat.mul_div_cancel _ Qp).le
  have price := P.scalar_bound (show 0<s.r by omega) (show 0<s.L by omega) jet
  have cast : (P.circuit.gates:ℝ)≤10000*(N+1:ℝ)^4*(work N:ℝ) := by exact_mod_cast price
  apply cast.trans ((mul_le_mul_of_nonneg_left w (by positivity)).trans _)
  let Z := Real.exp (20000*(N:ℝ)*(Nat.clog 2 (Nat.clog 2 N):ℝ)^2/Real.sqrt (Nat.clog 2 N))
  change 10000*(N+1:ℝ)^4*(2*(N:ℝ)^2*Z)≤20000*(N+1:ℝ)^6*Z
  have sq : (N:ℝ)^2≤(N+1:ℝ)^2 := pow_le_pow_left₀ (Nat.cast_nonneg N) (by linarith) 2
  calc
    _ = (20000*(N+1:ℝ)^4*(N:ℝ)^2)*Z := by ring
    _ ≤ (20000*(N+1:ℝ)^4*(N+1:ℝ)^2)*Z := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left sq (by positivity)) (Real.exp_pos _).le
    _ = _ := by ring

end Paper7.MainSparse

#print axioms Paper7.MainSparse.SourcePlan.scalar_bound
#print axioms Paper7.MainSparse.eventual_scalar_bound
