import Paper7.QuadraticVerifierPhysicalRelayEvents
import Paper7.QuadraticVerifierRankCount

namespace Paper7.QuadraticVerifier.RankReduction.Physical.Relay

def unsatisfied:Poly 0:=poly 1 (fun i=>i.elim0) (fun i=>i.elim0)
def residual {qs : List (Poly n)}:Result qs→(d : ℕ)×List (Poly d)
  | .inconsistent _=>⟨0,[unsatisfied]⟩
  | .reduced d rs _ _ _ _ _ _ _ _=>⟨d,rs⟩
def degreeRank {qs : List (Poly n)}:Result qs→ℕ
  | .inconsistent _=>0
  | .reduced _ rs _ _ _ _ _ _ _ _=>rs.length

theorem no_assignments:(zeroSet [unsatisfied]).card=0:=by
  apply Finset.card_eq_zero.mpr;apply Finset.eq_empty_iff_forall_notMem.mpr;intro x hx
  have h:unsatisfied.eval x=0:=(mem_zeroSet _ x).mp hx _ (List.mem_cons_self ..)
  simp [unsatisfied,Poly.eval,poly,dot,bil] at h

theorem raw_impossible:raw [unsatisfied]=[true]:=by decide

theorem source (qs : List (Poly n)) (a : Result qs):let t:=exchange (Tape.summary a);let g:=residual a
    inputs t=g.1 ∧ rank t=g.2.length ∧ payload t=Walsh.Stream.file g.2 ∧ (zeros g.2.get).card=(zeroSet qs).card:=by
  cases a with
  | inconsistent bad=>
    have empty:(zeroSet qs).card=0:=by
      apply Finset.card_eq_zero.mpr;apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx;exact bad x ((mem_zeroSet _ x).mp hx)
    refine ⟨rfl,rfl,?_,?_⟩
    · change [false,true]=false::raw [unsatisfied];rw [raw_impossible]
    · exact no_assignments.trans empty.symm
  | reduced d rs up down curved cap len solution linv rinv=>
    obtain ⟨i,r,b⟩:=observed d (rs.map Tape.encode)
    refine ⟨i,r.trans (List.length_map ..),?_,?_⟩
    · exact b
    · have eq:=Fintype.card_congr (solutionEquiv qs rs up down solution linv rinv)
      simpa only [Fintype.card_coe] using eq

theorem size_bounds (qs : List (Poly n)) (a : Result qs):let g:=residual a
    g.1≤n ∧ g.2.length≤qs.length+1 ∧ 2^g.2.length≤2*(2^degreeRank a) ∧ degreeRank a≤qs.length:=by
  cases a with
  | inconsistent no=>exact ⟨Nat.zero_le _,Nat.succ_le_succ (Nat.zero_le _),by change 2^1≤2*(2^0);decide,Nat.zero_le _⟩
  | reduced _ _ _ _ _ cap len _ _ _=>exact ⟨cap,len.trans (Nat.le_succ _),Nat.le_mul_of_pos_left _ (by decide : 0<2),len⟩

theorem bytes_length (rs : List (List Bool)) (d : ℕ) (each:∀x∈rs,x.length=polyCells d):
    (exchange (some (d,rs))).length=1+d+rs.length*(1+polyCells d):=by
  have tail (ys : List (List Bool)) (fixed:∀x∈ys,x.length=polyCells d):
      (ys.flatMap (fun r=>Event.rank::r.map .data)).length=ys.length*(1+polyCells d):=by
    induction ys with
    | nil=>simp
    | cons r ys ih=>
      have l:=fixed r (List.mem_cons_self ..)
      have rest:=ih (fun x hx=>fixed x (List.mem_cons_of_mem r hx))
      simp only [List.flatMap_cons,List.length_append,List.length_cons,List.length_map,l,rest,Nat.succ_mul];omega
  simp [exchange,tail rs each];omega

theorem record_extent (qs : List (Poly n)) (a : Result qs):
    (exchange (Tape.summary a)).length≤3+n+(qs.length+1)*(1+polyCells n):=by
  cases a with
  | inconsistent _=>change 3≤_;omega
  | reduced d rs _ _ _ cap len _ _ _=>
    change (exchange (some (d,rs.map Tape.encode))).length≤_
    rw [bytes_length _ _ (by intro r h;obtain ⟨q,_,rfl⟩:=List.mem_map.mp h;exact Tape.encode_length q),List.length_map]
    have mult:rs.length*(1+polyCells d)≤(qs.length+1)*(1+polyCells n):=Nat.mul_le_mul (len.trans (Nat.le_succ qs.length)) (Nat.add_le_add_left (Layout.monotone cap) 1)
    omega

end Paper7.QuadraticVerifier.RankReduction.Physical.Relay
#print axioms Paper7.QuadraticVerifier.RankReduction.Physical.Relay.source

