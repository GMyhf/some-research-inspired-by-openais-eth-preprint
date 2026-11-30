import Paper7.NativeDfsDirectorySpace
import Paper7.NativePhysicalStreamFile

/-! Resolve a child record into its original creation address on the
live tape. An inherited entry copies the parent's two complete
coordinates. A fresh packet receives the current creation frame
number and its actual packet number. -/
noncomputable section
namespace Paper7.NativeDfsNetwork.Directory.Creation
open NativePhysicalSlots.File NativePhysicalSlots.Stream NativeGraphTable NativeBinary
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public PermissionBareRecordRelation
open CircuitEncoding.Code PermissionBarePhysicalField
open scoped Classical

def startAt (src w i:Term k):Term k:=src.plus (i.times (w.plus (.constant 1)))
def link (a b u w x:Term k):Rel k:=
  .and (.pure_ (less x w)) (numeral b u (a.plus (.constant 1)) w x)
def saved (w:Term k):Term k:=w.plus w
def ancestor (src w x:Term k):Term k:=src.plus (x.times (saved w))
def route (b u width depth parent flag ptr:Term k):Plan k:=
  switch (.read flag)
    (.seq (word b u width depth) (word b u width ptr))
    (interval (ancestor parent width ptr) (saved width))
def cell (b u width depth parent dir w i:Term k):Plan k:=
  let a:=startAt dir w i
  select_ (link a.up b.up u.up w.up index) (route b.up u.up width.up depth.up parent.up a.up index)
def pair (bits depth id:ℕ):List Bool:=field bits depth++field bits id

theorem one_row (b u dim depth parent dir w i:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (cap:ℕ)
    (fresh:Bool) (id:ℕ) (old:List Bool)
    (grid:Powers m (b.eval v) (u.eval v) cap)
    (limit:w.eval v≤u.eval v) (idFit:id<w.eval v)
    (at_:view m ((startAt dir w i).eval v) (w.eval v+1)=reference fresh (w.eval v) id)
    (room:(startAt dir w i).eval v+w.eval v+1≤cap)
    (dimFit:2*dim.eval v≤u.eval v) (depthSmall:depth.eval v≤u.eval v)
    (depthFit:depth.eval v<2^dim.eval v) (ptrFit:id<2^dim.eval v)
    (parentBits:fresh=false→parent.eval v+id*(2*dim.eval v)+2*dim.eval v≤cap ∧
      view m (parent.eval v+id*(2*dim.eval v)) (2*dim.eval v)=old):
    text_ (u.eval v) m cap (cell b u dim depth parent dir w i) v=
      if fresh then pair (dim.eval v) (depth.eval v) id else old:=by
  let a:=startAt dir w i;let A:=a.eval v;let U:=u.eval v;let W:=w.eval v;let B:=dim.eval v
  have actual:view m A ([fresh]++field W id).length=([fresh]++field W id):=by
    rw [List.length_append,List.length_singleton,field_length,Nat.add_comm 1 W]
    exact at_
  obtain ⟨one,ptr⟩:=view_split m A [fresh] (field W id) actual
  have tag:m A=fresh:=List.cons.inj one |>.1
  have ptr':view m (A+1) W=field W id:=by simpa only [field_length,List.length_singleton] using ptr
  have idInside:id<U:=idFit.trans_le limit
  have choice (j:ℕ) (_:j<U):(link a.up b.up u.up w.up index).holds (extend v j) m cap↔j=id:=by
    change (less index w.up).holds (extend v j) ∧ _↔_
    rw [less_,index_value,Term.lifted]
    by_cases below:j<W
    · have checked_:=checked b.up u.up (a.up.plus (.constant 1)) w.up index (extend v j) m cap id
        (by simpa only [Term.lifted] using grid) (by simpa only [Term.lifted] using limit)
        (by rw [index_value,Term.lifted];exact below.le.trans limit)
        (by change a.up.eval _+1+w.up.eval _≤cap;rw [Term.lifted,Term.lifted];dsimp only [a] at *;omega)
        (by rw [Term.lifted];exact idFit.trans Nat.lt_two_pow_self)
        (by rw [index_value,Term.lifted];exact below.trans Nat.lt_two_pow_self)
        (by change view m (a.up.eval _+1) (w.up.eval _)=_;rw [Term.lifted,Term.lifted];exact ptr')
      rw [and_iff_right below,checked_,index_value,eq_comm]
    · exact iff_of_false (fun h=>below h.1) (fun e=>below (e▸idFit))
  have pick:=selected_ (link a.up b.up u.up w.up index) (route b.up u.up dim.up depth.up parent.up a.up index)
    U m cap id v idInside choice
  apply pick.trans;unfold route;rw [switch_]
  have fromTape:(PermissionBareRecordRelation.Rel.read a.up).holds (extend v id) m cap↔fresh=true:=by
    change a.up.eval _<cap ∧ m (a.up.eval _:ℕ)=true↔_
    rw [Term.lifted,show m (a.eval v)=fresh from tag,and_iff_right (by dsimp only [a];omega)]
  rw [propext fromTape]
  cases fresh with
  | true=>
    rw [if_pos rfl];change text_ _ m cap (word b.up u.up dim.up depth.up) _++text_ _ m cap (word b.up u.up dim.up index) _=_
    have size_:B≤U:=by dsimp only [B,U];omega
    rw [word_ b.up u.up dim.up depth.up U _ m cap (by simpa only [Term.lifted] using grid)
      (by simpa only [Term.lifted] using size_) (by simpa only [Term.lifted] using size_)
      (by simpa only [Term.lifted] using depthSmall) (by simpa only [Term.lifted] using depthFit),
      word_ b.up u.up dim.up index U _ m cap (by simpa only [Term.lifted] using grid)
      (by simpa only [Term.lifted] using size_) (by simpa only [Term.lifted] using size_)
      (by rw [index_value,Term.lifted];exact idInside.le) (by rw [index_value,Term.lifted];exact ptrFit)]
    simp only [Term.lifted,index_value,pair,if_true]
  | false=>
    rw [if_neg (by decide: false≠true)]
    have byteLen:(saved dim.up).eval (extend v id)=2*B:=by change dim.up.eval _+dim.up.eval _=_;rw [Term.lifted];omega
    have ptrAddr:(ancestor parent.up dim.up index).eval (extend v id)=parent.eval v+id*(2*B):=by
      change parent.up.eval _+(index.times (saved dim.up)).eval _=_;rw [Term.lifted,Term.times_value,index_value,byteLen]
    have data:=parentBits rfl
    have window:=interval_ (ancestor parent.up dim.up index) (saved dim.up) U (extend v id) m cap
      (byteLen ▸ dimFit) (by rw [ptrAddr,byteLen];exact data.1)
    rw [window,ptrAddr,byteLen];exact data.2
end Paper7.NativeDfsNetwork.Directory.Creation
#print axioms Paper7.NativeDfsNetwork.Directory.Creation.one_row
