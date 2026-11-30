import Paper7.PermissionBarePortField

/-! Address an endpoint by its common component number and side.
All twelve original, reserved and regular branches are finite source
instructions. Their output is the genuine compact physical address. -/
namespace Paper7.PermissionBarePortLookup
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public
open PermissionBareRecordRelation PermissionBarePortNumber PermissionBarePhysicalField
open PermissionBarePortField PermissionBareVacantProgram

def regularCount:Term 7:=n₀.minus ((Term.constant 2).times count)
def rows_:Term 7:=(Term.constant 4).times n₀
def localCount (t:Tag):Term 7:=match t with|.free ..=>regularCount|_=>count
def twice_ (x:Term d):Term d:=(Term.constant 2).times x
def three (x:Term d):Term d:=(Term.constant 3).times x
def rowCode (K i:Term d):Tag→Term d
  | .old b=>(twice_ i).plus (.constant b.toNat)
  | .special j b=>(twice_ (K.plus ((three i).plus (.constant j.val)))).plus (.constant b.toNat)
  | .free j b=>(twice_ (K.plus ((three K).plus ((twice_ i).plus (.constant j.val))))).plus (.constant b.toNat)

theorem rowValue (K i:Term d) (t:Tag) (v:Fin d→ℕ):
    (rowCode K i t).eval v=number (K.eval v) (i.eval v) t:=by
  cases t <;>simp only [rowCode,number,twice_,three,Term.plus,Term.eval,Bin.eval,Term.times_value]

def inverseArgs:Fin 9→Term 10:=Fin.lastCases index.up (Fin.lastCases index (fun i=>(Term.var i).up.up.up))
theorem handoff (v:Fin 7→ℕ) (r y i:ℕ):
    Family.Window.args inverseArgs (extend (extend (extend v r) y) i)=extend (extend v i) y:=by
  let e:=extend (extend (extend v r) y) i
  funext j;refine Fin.lastCases ?_ (fun a=>?_) j
  · simp only [Family.Window.args,inverseArgs,Fin.lastCases_last,Term.lifted,index_value,extend]
  · refine Fin.lastCases ?_ (fun b=>?_) a
    · simp only [Family.Window.args,inverseArgs,Fin.lastCases_castSucc,Fin.lastCases_last,index_value,extend]
    · simp only [Family.Window.args,inverseArgs,Fin.lastCases_castSucc,Term.lifted,Term.eval,extend]

def one (rev:Bool) (t:Tag):Rel 9:=.ex (localCount t).up.up (.and
  (.pure_ (.eq (index (k:=7)).up.up (rowCode count.up.up.up index t))) ((port rev t).test.pull inverseArgs))

def anyOf (l:List (Rel d)):Rel d:=l.foldr Rel.or (.not (.pure_ (.eq (.constant 0) (.constant 0))))
theorem any_ (l:List (Rel d)) (v:Fin d→ℕ) (m:ℤ→Bool) (a:ℕ):
    (anyOf l).holds v m a↔∃p∈l,p.holds v m a:=by
  induction l with
  | nil=>simp [anyOf,Rel.holds,Test.holds]
  | cons p l ih=>change (p.holds v m a∨(anyOf l).holds v m a)↔_;rw [ih];simp
def allPorts (rev:Bool):Rel 9:=anyOf (tags.map (one rev))

theorem search (rev:Bool) (v:Fin 7→ℕ) (m:ℤ→Bool) (limit K F r y:ℕ) (f:Port K F→ℕ)
    (hK:count.eval v=K) (hF:regularCount.eval v=F)
    (look:∀t:Tag,∀i:Fin (extent K F t),Exact (port rev t) (extend v i.val) m limit (f (at_ K F t i))):
    (allPorts rev).holds (extend (extend v r) y) m limit ↔ ∃p:Port K F,r=(enumerated K F p).val∧y=f p:=by
  have extent_ (t:Tag):(localCount t).eval v=extent K F t:=by cases t <;>first|exact hK|exact hF
  have branch (t:Tag):(one rev t).holds (extend (extend v r) y) m limit↔
      ∃i:Fin (extent K F t),r=(enumerated K F (at_ K F t i)).val ∧ y=f (at_ K F t i):=by
    simp only [one,Rel.holds,Test.holds,Term.lifted,index_value,rowValue,hK,Rel.pulled,handoff,extent_]
    constructor
    · rintro ⟨i,hi,at_,y_⟩;let I:Fin (extent K F t):=⟨i,hi⟩
      exact ⟨I,at_.trans (printed K F t I).symm,((look t I).2 y).mp y_⟩
    · rintro ⟨i,at_,hit⟩
      exact ⟨i.val,i.isLt,at_.trans (printed K F t i),((look t i).2 y).mpr hit⟩
  rw [allPorts,any_];constructor
  · rintro ⟨p,hp,hit⟩;obtain ⟨t,_,rfl⟩:=List.mem_map.mp hp
    obtain ⟨i,idx,val_⟩:=(branch t).mp hit;exact ⟨at_ K F t i,idx,val_⟩
  · rintro ⟨p,idx,val_⟩;obtain ⟨t,i,rfl⟩:=covers p
    exact ⟨one rev t,List.mem_map.mpr ⟨t,listed t,rfl⟩,(branch t).mpr ⟨i,idx,val_⟩⟩

def result (f:Port K F→ℕ) (n:ℕ):ℕ:=if h:n<total K F then f ((enumerated K F).symm ⟨n,h⟩) else 0
theorem at_result (f:Port K F→ℕ) (p:Port K F):result f (enumerated K F p).val=f p:=by
  simp only [result,dif_pos (enumerated K F p).isLt,Fin.eta,Equiv.symm_apply_apply]

theorem located (rev:Bool) (v:Fin 7→ℕ) (m:ℤ→Bool) (lim K F r y:ℕ) (f:Port K F→ℕ)
    (hK:count.eval v=K) (hF:regularCount.eval v=F) (live:r<total K F)
    (look:∀t:Tag,∀i:Fin (extent K F t),Exact (port rev t) (extend v i.val) m lim (f (at_ K F t i))):
    (allPorts rev).holds (extend (extend v r) y) m lim ↔ y=result f r:=by
  rw [search rev v m lim K F r y f hK hF look]
  constructor
  · rintro ⟨p,rfl,yes⟩;rwa [at_result]
  · intro yes;let p:=(enumerated K F).symm ⟨r,live⟩
    have at_:r=(enumerated K F p).val:=(congrArg Fin.val ((enumerated K F).apply_symm_apply ⟨r,live⟩)).symm
    exact ⟨p,at_,yes.trans ((congrArg (result f) at_).trans (at_result f p))⟩

end Paper7.PermissionBarePortLookup
#print axioms Paper7.PermissionBarePortLookup.located
