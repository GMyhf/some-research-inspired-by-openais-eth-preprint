import Paper7.AlgebraSwitchWitness

/-! At the source constant floor((N-1)/24), both colours are still
available even after discarding the endpoints of the first chosen arc.
The resulting genuinely disjoint ordered blocks sit in one ambient
Hamiltonian rotation and every block has opposite physical colours. -/
namespace Paper7.PermissionBalancedFour
open Finset MixedDraw HCSwitch
variable {N:ℕ}
def quota (N:ℕ):ℕ:=(N-1)/24
def Balanced (C:Arc (Fin N)→Bool):Prop:=∀h,N*(N-1)≤3*(colors C h).card

theorem next (C:Arc (Fin N)→Bool)(bal:Balanced C)(xs:List (Draw (Fin N)))(room:xs.length<quota N):
    ∃z,hit C (used xs) z:=by
  classical
  let U:=used xs
  have count_:U.card≤4*xs.length:=used_size xs
  have slack:24*(xs.length+1)≤N-1:=by unfold quota at room;omega
  have pos:0<N:=by omega
  have target (h:Bool):1+2*(U.card+2)*Fintype.card (Fin N)≤(colors C h).card:=by
    rw [Fintype.card_fin]
    have m:3*(2*(U.card+2))+1≤N-1:=by omega
    have r: (3*(2*(U.card+2))+1)*N≤(N-1)*N:=Nat.mul_le_mul_right _ m
    have rr: 3*(2*(U.card+2)*N)+N≤N*(N-1):=by simpa only [Nat.add_mul,one_mul,Nat.mul_assoc,Nat.mul_comm (N-1) N] using r
    have balance:=bal h
    omega
  have h:=lower C U 1 (target false) (target true)
  have positive:0<Fintype.card {z:Draw (Fin N)//hit C U z}:=by omega
  obtain ⟨z⟩:=Fintype.card_pos_iff.mp positive
  exact ⟨z.val,z.property⟩

theorem sample (C:Arc (Fin N)→Bool)(bal:Balanced C):
    ∀k,k≤quota N→∃xs:List (Draw (Fin N)),xs.length=k ∧ Legal xs ∧ ∀z∈xs,C (first z)≠C (second z):=by
  intro k;induction k with
  | zero=>intro _;exact ⟨[],rfl,True.intro,by simp⟩
  | succ k ih=>intro small
               obtain ⟨xs,len,legal,mixed⟩:=ih (by omega)
               obtain ⟨z,ok,off⟩:=next C bal xs (by omega)
               refine ⟨z::xs,by simp [len],⟨ok,legal⟩,?_⟩
               intro y mem;rcases List.mem_cons.mp mem with rfl|t
               · exact off
               · exact mixed y t

theorem original (C:Arc (Fin N)→Bool)(bal:Balanced C):
    ∃(fit:4*quota N≤N)(σ:Equiv.Perm (Fin N))(pick:Fin (quota N)→Bool→Fin 3),
      ∀b,C (directed (ring fit σ) b (false,pick b false))≠C (directed (ring fit σ) b (true,pick b true)):=by
  obtain ⟨xs,hlen,legal,live⟩:=sample C bal (quota N) le_rfl
  rw [←hlen]
  refine ⟨fits xs legal,realization xs legal,picks xs,?_⟩
  intro b;rw [arc_first,arc_second];exact live _ (List.get_mem ..)

#print axioms next
#print axioms sample
#print axioms original
end Paper7.PermissionBalancedFour
