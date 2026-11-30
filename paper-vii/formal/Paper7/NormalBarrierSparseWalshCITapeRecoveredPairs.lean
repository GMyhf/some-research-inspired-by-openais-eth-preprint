import Paper7.NormalBarrierSparseWalshCITapePhysicalContraction
import Paper7.NormalBarrierSparseWalshCIOutput

/-! Mathematical contents of the exact terminal coefficient tape.
Every original nonzero address occurs once with its signed integer
Walsh coefficient, after the optional leading dummy bit is removed. -/
noncomputable section
namespace Paper7.NormalBarrier.SparseWalshCI.RecoveredPairs
open QuadraticVerifier QuotientRecovery TraceSlices TapeSeed SparseRounds ModelProjection PhysicalRounds
open scoped Classical
set_option maxRecDepth 8000
set_option maxHeartbeats 1000000

theorem presentSum {I:Type} [DecidableEq I] (xs:List (I×ℤ)) (un:(xs.map Prod.fst).Nodup) (e:I×ℤ) (inside:e∈xs):KeyedSums.sum_ e.1 xs=e.2:=by
  induction xs with
  | nil=>exact (List.not_mem_nil inside).elim
  | cons a xs ih=>
    obtain ⟨fresh,uniq⟩:=List.nodup_cons.mp un
    rcases List.mem_cons.mp inside with h|rest
    · subst e;change (if a.1=a.1 then a.2 else 0)+KeyedSums.sum_ a.1 xs=_
      rw [if_pos rfl,KeyedSums.absent _ _ fresh,add_zero]
    · have ne:a.1≠e.1:=fun eq_=>fresh (eq_ ▸ List.mem_map_of_mem rest)
      change (if a.1=e.1 then a.2 else 0)+KeyedSums.sum_ e.1 xs=_
      rw [if_neg ne,zero_add,ih uniq rest]
def keys (a:Problem) (t:ℕ) (tp:0<t):=((iter a t tp (rounds a.p)).xs).map Prod.fst
theorem itemValue (a:Problem) (t:ℕ) (tp:0<t) (e:X a.p.v×ℤ) (h:e∈(iter a t tp (rounds a.p)).xs):e.2=target a.p.c e.1:=
  (presentSum _ (iter a t tp (rounds a.p)).unique e h).symm.trans (congrFun (exact_ a t tp) e.1)
theorem relevant (a:Problem) (t:ℕ) (tp:0<t) (x:X a.p.v) (nz:target a.p.c x≠0):x∈keys a t tp:=by
  by_contra absent
  exact nz (((congrFun (exact_ a t tp) x).symm).trans (KeyedSums.absent _ _ absent))
def coeff (p:Origin) (x:X p.v):=target p.c x/(2:ℤ)^(p.v-p.n)
def original (p:Origin) (x:X p.v):=(prepare p.n).project x
def pair (p:Origin) (x:X p.v):=(original p x,coeff p x)
def live (a:Problem) (t:ℕ) (tp:0<t):=(keys a t tp).filter (fun x=>decide (target a.p.c x≠0))
def pairs (a:Problem) (t:ℕ) (tp:0<t):=(live a t tp).map (pair a.p)
theorem active (a:Problem) (t:ℕ) (tp:0<t) (x:X a.p.v):x∈live a t tp↔target a.p.c x≠0:=by
  simp only [live,List.mem_filter,decide_eq_true_eq];exact ⟨And.right,fun h=>⟨relevant a t tp x h,h⟩⟩
theorem image {p:Origin} {x:X p.v} (nz:target p.c x≠0):∃u:X p.n,(prepare p.n).embed u=x ∧ walsh (predicate p.c) u≠0:=by
  have mapped:x∈(support (predicate p.c)).map (prepare p.n).embed:=(prepared (predicate p.c)).2.2.2.1 ▸ (member _ _).mpr nz
  obtain ⟨u,h,eq_⟩:=Finset.mem_map.mp mapped;exact ⟨u,eq_,(member _ _).mp h⟩
theorem embed_coeff (p:Origin) (u:X p.n):coeff p ((prepare p.n).embed u)=walsh (predicate p.c) u:=by
  unfold coeff target;rw [(prepared (predicate p.c)).2.2.2.2.1]
  exact Int.mul_ediv_cancel_left _ (by positivity)
theorem bound (p:Origin) (x:X p.v):|coeff p x|≤(2:ℤ)^p.n:=by
  by_cases nz:target p.c x=0
  · unfold coeff;rw [nz,Int.zero_ediv,abs_zero];positivity
  · obtain ⟨u,rfl,_⟩:=image nz;rw [embed_coeff];exact walsh_bound ..
theorem zero (p:Origin):coeff p 0=(accepted p.c.eval:ℤ):=zero_readout p.c
theorem member_ (a:Problem) (t:ℕ) (tp:0<t) (u:X a.p.n) (z:ℤ):
    (u,z)∈pairs a t tp↔walsh (predicate a.p.c) u≠0 ∧ z=walsh (predicate a.p.c) u:=by
  constructor
  · intro hit;obtain ⟨x,h,eq_⟩:=List.mem_map.mp hit
    obtain ⟨v,rfl,nz⟩:=image ((active a t tp x).mp h)
    change ((prepare a.p.n).project ((prepare a.p.n).embed v),coeff a.p ((prepare a.p.n).embed v))=(u,z) at eq_
    rw [project_embed,embed_coeff] at eq_;obtain ⟨rfl,rfl⟩:=Prod.mk.inj eq_;exact ⟨nz,rfl⟩
  · rintro ⟨nz,rfl⟩;apply List.mem_map.mpr
    refine ⟨(prepare a.p.n).embed u,(active ..).2 ?_,?_⟩
    · change walsh (extended (predicate a.p.c)) ((prepare a.p.n).embed u)≠0
      rw [(prepared (predicate a.p.c)).2.2.2.2.1];exact mul_ne_zero (by positivity) nz
    · change ((prepare a.p.n).project ((prepare a.p.n).embed u),coeff a.p ((prepare a.p.n).embed u))=_
      rw [project_embed,embed_coeff]
theorem nodup (a:Problem) (t:ℕ) (tp:0<t):((pairs a t tp).map Prod.fst).Nodup:=by
  rw [pairs,List.map_map];change ((live a t tp).map (original a.p)).Nodup
  apply List.Nodup.map_on _ ((iter a t tp (rounds a.p)).unique.filter _)
  intro x hx y hy eq_;obtain ⟨u,rfl,_⟩:=image ((active a t tp x).1 hx)
  obtain ⟨v,rfl,_⟩:=image ((active a t tp y).1 hy)
  change (prepare a.p.n).project ((prepare a.p.n).embed u)=(prepare a.p.n).project ((prepare a.p.n).embed v) at eq_
  rw [project_embed,project_embed] at eq_;rw [eq_]
theorem short (a:Problem) (t:ℕ) (tp:0<t):(pairs a t tp).length≤a.p.s:=by
  rw [pairs,List.length_map];apply (List.length_filter_le ..).trans
  rw [keys,List.length_map];exact (iter a t tp (rounds a.p)).short.trans (min_le_left ..)
end Paper7.NormalBarrier.SparseWalshCI.RecoveredPairs
#print axioms Paper7.NormalBarrier.SparseWalshCI.RecoveredPairs.member_
#print axioms Paper7.NormalBarrier.SparseWalshCI.RecoveredPairs.nodup
