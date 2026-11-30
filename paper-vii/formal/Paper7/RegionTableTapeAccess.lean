import Paper7.RegionTableTapeEncoding

namespace Paper7.RegionHierarchy.Tables.SequentialTable
open WordSimulation.MultiTape

def ctrl (started done_ value:Bool):Fin 3→Bool:=![started,done_,value]
def cells (xs:List Bool) (m:ℤ→Bool) (i:Fin 4) (z:ℤ) (h:Fin 4):Bool:=
  if i=1 ∧ h=2 then m z else (image xs (fun _=>false) 0 0).tape i z h
def stand (xs:List Bool) (m:ℤ→Bool) (p index:ℕ) (reg:Fin 3→Bool):Config 3 4 4:=
  ⟨reg,![(p:ℤ),(index:ℤ),0,0],cells xs m⟩

theorem as_stand (xs:List Bool) (m:ℤ→Bool) (p index:ℕ):
    image xs m p index=stand xs m p index (image xs m p index).register:=by
  apply Config.mk.injEq .. |>.mpr
  refine ⟨rfl,funext (heads xs m p index),?_⟩
  funext i z h;fin_cases i <;>fin_cases h <;>rfl

def changed (w:Option Bool) (m:ℤ→Bool) (p:ℕ):ℤ→Bool:=Function.update m (p:ℤ) (w.getD (m p))

def capture (w:Option Bool) (v:Query 3 4 4→Bool):Action 3 4 4:=
  ⟨ctrl true false (v (.inr (1,2))),fun i h=>if i=1 ∧ h=2 then w.getD (v (.inr (i,h))) else v (.inr (i,h)),fun _=>1⟩
def back (v:Query 3 4 4→Bool):Action 3 4 4:=
  let a:=v (.inr (0,3));let b:=v (.inr (1,3))
  ⟨ctrl true (a && b) (v (.inl 2)),fun i h=>v (.inr (i,h)),
    fun i=>if i=0 then (if a then 1 else 0) else if i=1 then (if b then 1 else 0) else 1⟩
def rule (w:Option Bool) (v:Query 3 4 4→Bool):Option (Action 3 4 4):=
  if v (.inl 1) then none else some (if v (.inl 0) then back v else capture w v)
def returner (w:Option Bool):Machine 3 4 4:=⟨Vector.ofFn (fun i=>rule w (decodeKey i))⟩
theorem fetched (w:Option Bool) (z:Config 3 4 4):(returner w).table[code (read z)]=rule w (read z):=by
  change (Vector.ofFn _)[(code (read z)).val]=_;rw [Vector.getElem_ofFn,decode_code]

theorem seen (w:Option Bool) (xs:List Bool) (m:ℤ→Bool) (p a:ℕ):
    step (returner w) (stand xs m p a (ctrl false false false))=stand xs (changed w m a) p a (ctrl true false (m a)):=by
  let z:=stand xs m p a (ctrl false false false)
  have fetch:(returner w).table[code (read z)]=some (capture w (read z)):=by rw [fetched];rfl
  change applyAction (WordSimulation.MultiTape.result (returner w) (code (read z))) z=_
  rw [WordSimulation.MultiTape.result,fetch,Option.getD_some]
  apply Config.mk.injEq .. |>.mpr
  refine ⟨rfl,?_,?_⟩
  · funext i;change z.head i+0=z.head i;exact Int.add_zero _
  · funext i pos h
    change (if pos=z.head i then (capture w (read z)).write i h else z.tape i pos h)=cells xs (changed w m a) i pos h
    by_cases target:i=1 ∧ h=2
    · obtain ⟨rfl,rfl⟩:=target
      change (if pos=(a:ℤ) then w.getD (m a) else m pos)=Function.update m (a:ℤ) (w.getD (m a)) pos
      rw [Function.update_apply]
    · simp only [capture,WordSimulation.MultiTape.read,Sum.elim_inr,z,stand,cells,if_neg target]
      split <;>rename_i eq
      · rw [eq]
      · rfl

theorem track3 (xs:List Bool) (m:ℤ→Bool) (i:Fin 4) (z:ℤ):cells xs m i z 3=decide (z=0):=by
  rw [cells,if_neg (fun h:i=1 ∧ (3:Fin 4)=2=>(by decide:(3:Fin 4)≠2) h.2)]
  exact origin xs _ 0 0 i z

theorem home_step (w:Option Bool) (xs:List Bool) (m:ℤ→Bool) (p a:ℕ) (bit:Bool):
    step (returner w) (stand xs m p a (ctrl true false bit))=stand xs m (p-1) (a-1) (ctrl true (decide (p=0 ∧ a=0)) bit):=by
  let z:=stand xs m p a (ctrl true false bit)
  have fetch:(returner w).table[code (read z)]=some (back (read z)):=by rw [fetched];rfl
  have first:read z (.inr (0,3))=decide (p=0):=by change cells xs m 0 (p:ℤ) 3=_;rw [track3];simp
  have second:read z (.inr (1,3))=decide (a=0):=by change cells xs m 1 (a:ℤ) 3=_;rw [track3];simp
  change applyAction (WordSimulation.MultiTape.result (returner w) (code (read z))) z=_
  rw [WordSimulation.MultiTape.result,fetch,Option.getD_some]
  apply Config.mk.injEq .. |>.mpr
  refine ⟨?_,?_,?_⟩
  · change ctrl true (read z (.inr (0,3)) && read z (.inr (1,3))) bit=_
    rw [first,second];by_cases hp:p=0 <;>by_cases ha:a=0 <;>simp [hp,ha]
  · funext i;fin_cases i
    · change (p:ℤ)+displacement (if read z (.inr (0,3)) then 1 else 0)=((p-1:ℕ):ℤ)
      rw [first];cases p <;>simp [displacement]
    · change (a:ℤ)+displacement (if read z (.inr (1,3)) then 1 else 0)=((a-1:ℕ):ℤ)
      rw [second];cases a <;>simp [displacement]
    · rfl
    · rfl
  · funext i pos h;change (if pos=z.head i then z.tape i (z.head i) h else z.tape i pos h)=z.tape i pos h
    split <;>rename_i eq
    · rw [eq]
    · rfl

end Paper7.RegionHierarchy.Tables.SequentialTable
#print axioms Paper7.RegionHierarchy.Tables.SequentialTable.seen
#print axioms Paper7.RegionHierarchy.Tables.SequentialTable.home_step

