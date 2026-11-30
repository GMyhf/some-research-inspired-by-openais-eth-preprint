import Paper7.WilliamsIKWProtocolInteger

/-! Perfect completeness and prefix-local soundness of integer sum-check.
A false integer claim may survive an accepted transcript only at a root
of two different univariate polynomials on that exact prefix. -/
noncomputable section
namespace Paper7.WilliamsIKW.SumCheck
open scoped Classical
abbrev Strategy:=ℕ→List ℤ→ZPoly
def check {Q:ℕ} (e:Expr) (a:Strategy) (pre:List ℤ) (c:ℤ):List (Fin Q)→Prop
  | []=>c=e.at_ pre
  | z::zs=>c=(a zs.length pre).eval 0+(a zs.length pre).eval 1 ∧
      check e a (pre++[(z.val:ℤ)]) ((a zs.length pre).eval (z.val:ℤ)) zs
def bad (Q:ℕ) (e:Expr) (a:Strategy) (k:ℕ) (pre:List ℤ):Finset (Fin Q):=
  if a k pre=honest e k pre then ∅ else Finset.univ.filter (fun z=>(a k pre).eval (z.val:ℤ)=(honest e k pre).eval (z.val:ℤ))
def collision {Q:ℕ} (e:Expr) (a:Strategy) (pre:List ℤ):List (Fin Q)→Prop
  | []=>False
  | z::zs=>z∈bad Q e a zs.length pre ∨ collision e a (pre++[(z.val:ℤ)]) zs
theorem actual {Q:ℕ} (e:Expr) (pre:List ℤ) (zs:List (Fin Q)):check e (honest e) pre (total e pre zs.length) zs := by
  induction zs generalizing pre with
  | nil=>simp [check,total,cube,atBits]
  | cons z zs ih=>
    refine ⟨cut e pre zs.length,?_⟩
    rw [honest_eval];exact ih _
theorem forced {Q:ℕ} (e:Expr) (a:Strategy) (pre:List ℤ) (c:ℤ) (zs:List (Fin Q))
    (wrong:c≠total e pre zs.length) (ok:check e a pre c zs):collision e a pre zs:=by
  induction zs generalizing pre c with
  | nil=>exact (wrong (by simpa [check,total,cube,atBits] using ok)).elim
  | cons z zs ih=>
    have neq:a zs.length pre≠honest e zs.length pre:=by
      intro eq_;apply wrong;exact ok.1.trans ((congrArg (fun p:ZPoly=>p.eval 0+p.eval 1) eq_).trans (cut e pre zs.length).symm)
    by_cases hit:(a zs.length pre).eval (z.val:ℤ)=(honest e zs.length pre).eval (z.val:ℤ)
    · exact Or.inl (by simp [bad,neq,hit])
    · exact Or.inr (ih _ _ (fun h=>hit (h.trans (honest_eval e zs.length pre (z.val:ℤ)).symm)) ok.2)
theorem limited (Q D:ℕ) (p q:ZPoly) (ne:p≠q) (lp:p.natDegree≤D) (lq:q.natDegree≤D):
    ((Finset.univ:Finset (Fin Q)).filter (fun z=>p.eval (z.val:ℤ)=q.eval (z.val:ℤ))).card≤D:=by
  let hits:=(Finset.univ:Finset (Fin Q)).filter (fun z=>p.eval (z.val:ℤ)=q.eval (z.val:ℤ))
  let enc:Fin Q↪ℤ:=⟨fun n=>(n.val:ℤ),fun i j h=>Fin.ext (Int.ofNat_inj.mp h)⟩
  have nz:p-q≠0:=sub_ne_zero.mpr ne
  have subset:hits.map enc⊆(p-q).roots.toFinset:=by
    intro z h;obtain ⟨i,inside,rfl⟩:=Finset.mem_map.mp h
    apply Multiset.mem_toFinset.mpr;apply (_root_.Polynomial.mem_roots nz).mpr
    change (p-q).eval (i.val:ℤ)=0
    rw [_root_.Polynomial.eval_sub,sub_eq_zero];exact (Finset.mem_filter.mp inside).2
  have bound:= (Finset.card_le_card subset).trans ((Multiset.toFinset_card_le _).trans ((_root_.Polynomial.card_roots' _).trans
    ((_root_.Polynomial.natDegree_sub_le ..).trans (max_le lp lq))))
  rw [Finset.card_map] at bound;exact bound
theorem badSize (Q D:ℕ) (e:Expr) (a:Strategy) (k:ℕ) (pre:List ℤ) (eh:e.degree≤D) (ah:(a k pre).natDegree≤D):
    (bad Q e a k pre).card≤D:=by
  unfold bad;split
  · simp
  · next ne=>exact limited Q D _ _ ne ah ((honest_degree e k pre).trans eh)
theorem at_prefix {Q:ℕ} (e:Expr) (a:Strategy) (pre:List ℤ) (zs:List (Fin Q)) (c:collision e a pre zs):
    ∃i:Fin zs.length,zs[i.val]∈bad Q e a (zs.length-(i.val+1)) (pre++((zs.take i.val).map (fun z=>(z.val:ℤ)))):=by
  induction zs generalizing pre with
  | nil=>exact c.elim
  | cons z zs ih=>
    rcases c with hit|rest
    · exact ⟨⟨0,Nat.succ_pos _⟩,by simpa using hit⟩
    · obtain ⟨i,hit⟩:=ih _ rest
      refine ⟨i.succ,?_⟩
      simpa only [Fin.val_succ,List.getElem_cons_succ,List.length_cons,Nat.add_sub_add_right,List.take_succ_cons,List.map_cons,
        List.append_assoc,List.singleton_append] using hit
end Paper7.WilliamsIKW.SumCheck
#print axioms Paper7.WilliamsIKW.SumCheck.forced
#print axioms Paper7.WilliamsIKW.SumCheck.badSize
#print axioms Paper7.WilliamsIKW.SumCheck.at_prefix
