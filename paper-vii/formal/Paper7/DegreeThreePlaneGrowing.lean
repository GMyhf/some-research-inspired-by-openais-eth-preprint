import Paper7.DegreeThreePlaneFrontier

/-! Inserting another occurrence wire preserves distinct named endings
for every existing wire, and adds four fresh endings. All addresses are
actual graph edges, compulsory independently of the other wire states. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.PlaneCross.Growing
open Frontier
open scoped Classical
variable {L M:Type}
structure State (W:Wired L) (ps:List (Wired.Pair L)) where
  labels:Type
  net:Wired labels
  eq:W.Solutions ps≃net.G.Tour
  ports:W.E↪net.E
  tracks:(Fin ps.length×Fin 4)↪net.E
  separated:∀e i,ports e≠tracks i
  marks:∀z e,(eq z).Uses (ports e)↔z.val.Uses e
  compulsory:∀(t:net.G.Tour) i,t.Uses (tracks i)

def empty (W:Wired L):State W [] where
  labels:=L
  net:=W
  eq:=W.compileEquiv []
  ports:=Function.Embedding.refl _
  tracks:=⟨fun i=>Fin.elim0 i.1,fun a _ _=>Fin.elim0 a.1⟩
  separated:=fun _ i=>Fin.elim0 i.1
  marks:=fun _ _=>Iff.rfl
  compulsory:=fun _ i=>Fin.elim0 i.1

def unpack (W:Wired L) (p:Wired.Pair L) (ps:List (Wired.Pair L)):
    W.Solutions (p::ps)≃{u:W.Solutions ps//W.Constraint p u.val} where
  toFun z:=⟨⟨z.val,fun q h=>z.property q (List.mem_cons_of_mem p h)⟩,z.property p List.mem_cons_self⟩
  invFun z:=⟨z.val.val,by
    intro q h;rcases List.mem_cons.mp h with eq|h
    · exact eq ▸ z.property
    · exact z.val.property q h⟩
  left_inv _:=rfl
  right_inv _:=rfl

variable {W:Wired L} {ps:List (Wired.Pair L)}
def signals (s:State W ps) (p:Wired.Pair L):Wired.Pair s.net.E:=
  ⟨(s.ports (W.signal p.val.1),s.ports (W.signal p.val.2)),fun eq=>p.property (W.signal.injective (s.ports.injective eq))⟩

def lift (s:State W ps) (p:Wired.Pair L):W.Solutions (p::ps)≃
    {u:s.net.G.Tour//XorGraph.Exclusive s.net.G (signals s p).val.1 (signals s p).val.2 u}:=
  (unpack W p ps).trans (Equiv.subtypeEquiv s.eq (by
    intro z;unfold Wired.Constraint XorGraph.Exclusive
    have a:=(s.marks z (W.signal p.val.1)).symm
    have b:=(s.marks z (W.signal p.val.2)).symm
    exact or_congr (and_congr a (not_congr b)) (and_congr b (not_congr a))))

def across (s:State W ps) (cross:List (Fin ps.length)):List (s.net.E×Bool):=
  cross.flatMap (fun j=>List.ofFn (fun r:Fin 4=>(s.tracks (j,r),![false,true,false,true] r)))
theorem across_length (s:State W ps) (cross:List (Fin ps.length)):(across s cross).length=4*cross.length:=by
  induction cross with
  | nil=>rfl
  | cons _ _ ih=>unfold across at ih ⊢;simp only [List.flatMap_cons,List.length_append,List.length_ofFn,List.length_cons,ih];omega
theorem across_forced (s:State W ps) (cross:List (Fin ps.length)):
    ∀v∈across s cross,∀t:s.net.G.Tour,t.Uses v.1:=by
  intro v h t
  obtain ⟨u,_,hu⟩:=List.mem_flatMap.mp h
  obtain ⟨r,rfl⟩:=List.mem_ofFn.mp hu
  exact s.compulsory t (u,r)

def nextName {E D:Type} {k:ℕ} (old:(Fin k×Fin 4)↪E) (ext:E↪D) (fresh:Fin 4↪D) (z:Fin (k+1)×Fin 4):D:=
  Fin.cases (fresh z.2) (fun i=>ext (old (i,z.2))) z.1
def combined {E D:Type} {k:ℕ} (old:(Fin k×Fin 4)↪E) (ext:E↪D) (fresh:Fin 4↪D)
    (apart:∀e i,ext e≠fresh i):(Fin (k+1)×Fin 4)↪D:=by
  refine ⟨nextName old ext fresh,?_⟩
  rintro ⟨v,i⟩ ⟨w,j⟩ eq
  cases v using Fin.cases with
  | zero=>
    cases w using Fin.cases with
    | zero=>exact Prod.ext rfl (fresh.injective eq)
    | succ w=>
      have h:fresh i=ext (old (w,j)):=by simpa only [nextName,Fin.cases_zero,Fin.cases_succ] using eq
      exact (apart _ _ h.symm).elim
  | succ v=>
    cases w using Fin.cases with
    | zero=>
      have h:ext (old (v,i))=fresh j:=by simpa only [nextName,Fin.cases_zero,Fin.cases_succ] using eq
      exact (apart _ _ h).elim
    | succ w=>
      have h:ext (old (v,i))=ext (old (w,j)):=by simpa only [nextName,Fin.cases_succ] using eq
      obtain ⟨a,b⟩:=Prod.mk.inj (old.injective (ext.injective h))
      exact Prod.ext (congrArg Fin.succ a) b

def add (s:State W ps) (p:Wired.Pair L) (cross:List (Fin ps.length)):State W (p::ps):=by
  let pair:=signals s p
  let es:=across s cross
  let R:=Frontier.original s.net pair.val.1 pair.val.2 pair.property es true true (across_forced s cross)
  refine {
    labels:=Series.Labels s.net.E es.length
    net:=path s.net pair.val.1 pair.val.2 pair.property es
    eq:=(lift s p).trans R.tours
    ports:=s.ports.trans R.extent
    tracks:=combined s.tracks R.extent R.beam R.separate
    separated:=?_
    marks:=?_
    compulsory:=?_}
  · intro e z;obtain ⟨j,r⟩:=z
    cases j using Fin.cases with
    | zero=>exact R.separate (s.ports e) r
    | succ j=>
      change R.extent (s.ports e)≠nextName s.tracks R.extent R.beam (j.succ,r)
      unfold nextName;rw [Fin.cases_succ];exact fun eq=>s.separated e (j,r) (R.extent.injective eq)
  · intro z e;exact (R.tail (lift s p z) (s.ports e)).trans (s.marks (unpack W p ps z).val e)
  · intro t z;obtain ⟨j,r⟩:=z
    cases j using Fin.cases with
    | zero=>exact R.exposed t r
    | succ j=>
      obtain ⟨y,rfl⟩:=R.tours.surjective t
      change (R.tours y).Uses (nextName s.tracks R.extent R.beam (j.succ,r))
      unfold nextName;rw [Fin.cases_succ]
      exact (R.tail y (s.tracks (j,r))).mpr (s.compulsory y.val (j,r))

theorem added_size (s:State W ps) (p:Wired.Pair L) (cross:List (Fin ps.length)):
    Fintype.card (add s p cross).net.V=Fintype.card s.net.V+40*cross.length+8:=by
  have h:=Frontier.size s.net (signals s p).val.1 (signals s p).val.2 (signals s p).property (across s cross)
  exact h.trans (by have eq:=across_length s cross;omega)
end Paper7.DegreeThreeHamiltonian.PlaneCross.Growing
#print axioms Paper7.DegreeThreeHamiltonian.PlaneCross.Growing.add
#print axioms Paper7.DegreeThreeHamiltonian.PlaneCross.Growing.added_size
