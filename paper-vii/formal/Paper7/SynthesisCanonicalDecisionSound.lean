import Paper7.SynthesisCanonicalDegreeFile
import Paper7.SynthesisCanonicalCycle

/-! Relating the matrix procedure to the original independent signs of
the selected-arcs verifier and hence to the source pinned CNF. -/
noncomputable section
namespace Paper7.Synthesis.CanonicalDecision
open NativeDfsControl NativeDfsControl.Files PermissionBridgeOrdinary PermanentEncoding MatchingPermutation
open scoped BigOperators Classical
variable {V E:Type} {n:ℕ}

def castSign (G z:Fin n→Fin n→Bool) (e:Edge G):Bool:=z e.val.1 e.val.2
def mask (G z:Fin n→Fin n→Bool) (u v:Fin n):Bool:=G u v && z u v

theorem names (G z:Fin n→Fin n→Bool) (a b:Fin n):
    mask G z a b=true↔∃e:Edge G,src G e=a ∧ dst G e=b ∧ castSign G z e=true:=by
  constructor
  · intro h;obtain ⟨g,v⟩:=Bool.and_eq_true_iff.mp h;exact ⟨⟨(a,b),g⟩,rfl,rfl,v⟩
  · rintro ⟨⟨⟨u,v⟩,inside⟩,rfl,rfl,sel⟩;exact Bool.and_eq_true_iff.mpr ⟨inside,sel⟩

theorem single_iff (a b:E→V) (z:E→Bool) (G:V→V→Bool)
    (simple:Function.Injective (fun e=>(a e,b e)))
    (real:∀u v,G u v=true↔∃e,a e=u ∧ b e=v ∧ z e=true) (u:V):
    (∃!e,a e=u ∧ z e=true)↔∃!v,G u v=true:=by
  constructor
  · rintro ⟨e,⟨he,on⟩,unique⟩;refine ⟨b e,(real ..).mpr ⟨e,he,rfl,on⟩,?_⟩
    intro j h;obtain ⟨d,hd,v,yes⟩:=(real ..).mp h
    exact v.symm.trans (congrArg b (unique d ⟨hd,yes⟩))
  · rintro ⟨j,h,unique⟩;obtain ⟨e,he,v,on⟩:=(real ..).mp h
    refine ⟨e,⟨he,on⟩,?_⟩;rintro d ⟨hd,yes⟩
    exact simple (Prod.ext (hd.trans he.symm) ((unique _ ((real ..).mpr ⟨d,hd,rfl,yes⟩)).trans v.symm))

theorem orbit_iff (G:Fin n→Fin n→Bool) (f:Equiv.Perm (Fin n)) (root:Fin n)
    (succ:∀a b,G a b=true↔f a=b):
    (∀v,v∈PermissionBridgeReach.component G root)↔f.IsCycleOn Set.univ:=by
  constructor
  · intro h
    have turn (v:Fin n):f.SameCycle root v:=by
      have walk:=(PermissionBridgeReach.exact_ G root v).mp (h v)
      induction walk with
      | refl=>exact Equiv.Perm.SameCycle.refl f root
      | @tail x y _ edge ih=>
        rw [←(succ x y).mp edge];exact ih.apply_right
    exact ⟨f.bijective.bijOn_univ,fun x _ y _=>(turn x).symm.trans (turn y)⟩
  · intro h
    have go (k:ℕ):(f^k) root∈PermissionBridgeReach.component G root:=by
      induction k with
      | zero=>simpa only [pow_zero,Equiv.Perm.one_apply] using PermissionBridgeReach.root G root
      | succ k ih=>
        rw [pow_succ',Equiv.Perm.mul_apply]
        exact PermissionBridgeReach.closed G root ih ((succ ..).mpr rfl)
    intro v
    exact HamiltonianClock.orbit_position f root h v ▸ go (HamiltonianClock.position f root h v)

def query (G z:Fin n→Fin n→Bool) (root:Fin n):ReachQuery:=⟨⟨n,mask G z⟩,root⟩

theorem exact_ (G z:Fin n→Fin n→Bool) (root:Fin n):
    accepts (query G z root)↔(CanonicalCycle.verifier G root).eval (castSign G z)=true:=by
  let s:=castSign G z
  let q:=query G z root
  have fw (u:Fin n):(∃!e,src G e=u ∧ s e=true)↔∃!v,mask G z u v=true:=
    single_iff (src G) (dst G) s (mask G z) (fun _ _ h=>Subtype.ext h) (names G z) u
  have bw (u:Fin n):(∃!e,dst G e=u ∧ s e=true)↔∃!v,mask G z v u=true:=by
    apply single_iff (dst G) (src G) s (fun a b=>mask G z b a)
    · intro a b h;exact Subtype.ext (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
    · intro a b;rw [names];apply exists_congr;intro e;dsimp only [s];tauto
  have full:Cover (src G) (dst G) s↔rows true q ∧ rows false q:=by
    constructor
    · intro h;exact ⟨fun v=>(fw v).mp (h.1 v),fun v=>(bw v).mp (h.2 v)⟩
    · rintro ⟨a,b⟩;exact ⟨fun v=>(fw v).mpr (a v),fun v=>(bw v).mpr (b v)⟩
  have cyclic (h:Cover (src G) (dst G) s):(∀v,v∈PermissionBridgeReach.component q.graph.edge root)↔
      (perm (src G) (dst G) s h).IsCycleOn Set.univ:=by
    apply orbit_iff;intro a b;change mask G z a b=true↔_
    rw [names];constructor
    · rintro ⟨e,rfl,rfl,on⟩
      exact ((selected_iff (src G) (dst G) (fun _ _ eq=>Subtype.ext eq) s h e).mpr on).symm
    · intro eq;let e:=chosen (src G) (dst G) s h a
      have w:=chosen_spec (src G) (dst G) s h a
      exact ⟨e,w.1,eq,w.2⟩
  rw [CanonicalCycle.verifier,MatchingCircuit.hamiltonian_correct (src G) (dst G) _ _
    (GraphEdgeLists.mem_out G) (GraphEdgeLists.mem_incoming G)]
  constructor
  · rintro ⟨a,b,all⟩;let cov:=full.mpr ⟨a,b⟩;exact ⟨cov,(cyclic cov).mp all⟩
  · rintro ⟨h,c⟩;exact ⟨(full.mp h).1,(full.mp h).2,(cyclic h).mpr c⟩

end Paper7.Synthesis.CanonicalDecision
#print axioms Paper7.Synthesis.CanonicalDecision.exact_
