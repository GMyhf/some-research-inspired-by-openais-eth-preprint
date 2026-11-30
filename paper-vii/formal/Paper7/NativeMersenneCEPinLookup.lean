import Paper7.NativeMersenneCEPinFormula
import Paper7.NativeMersenneCEOriginalMachine
import Paper7.NativePhysicalGroupScan

/-! Read a selected edge's actual packet, slot and both group symbols
from the graph printer's binary output. Bounded recovery searches only
public packet/slot numbers; the two unary bits are determined locally. -/
noncomputable section
namespace Paper7.NativeMersenne.GraphFirst.PinFile
open NativeBinary NativePhysicalSlots NativePhysicalSlots.File NativePhysicalSlots.Stream
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public PermissionBareRecordRelation
open ModeLabels NativePhysicalSlots.Packing NativeGraphTrial Interpreter Flat BooleanTree PermissionBarePhysicalField

structure Params (d:ℕ) where
  limit : Term d
  edges : Term d
  axis : Term d
  packs : Term d
  edgeWidth : Term d
  packWidth : Term d
  slots : Term d
  choice : Term d

def Params.up (T:Params d):Params (d+1):=
  ⟨T.limit.up,T.edges.up,T.axis.up,T.packs.up,T.edgeWidth.up,T.packWidth.up,T.slots.up,T.choice.up⟩
def Params.bank (T:Params d):Term d:=T.edges.times ((T.packWidth.plus T.axis).plus (.constant 2))
def old (s:ℕ):=geometry (placement (chosenTag s)) (fun _=>false) (fun _=>false)
def codes (s:ℕ):=File.words (labels (chosenTag s))
def bytes (s:ℕ):=old s++codes s

structure Seen (s:ℕ) (T:Params d) (v:Fin d→ℕ) (m:ℤ→Bool) (C:ℕ) : Prop where
  grid : Powers m (T.limit.eval v) (T.limit.eval v) C
  edge : T.edges.eval v=Scale.edges s
  axis : T.axis.eval v=Scale.a s
  packet : T.packs.eval v=totalPackets s
  width : T.edgeWidth.eval v=(Scale.edges s).size
  pw : T.packWidth.eval v=(totalPackets s).size
  slots : T.slots.eval v=2^Scale.a s
  choice : T.choice.eval v=Scale.k s
  budgets : max (max (Scale.edges s) (totalPackets s)) (max 64 (2^Scale.a s))<T.limit.eval v
  room : (bytes s).length≤C
  old_ : view m 0 (old s).length=old s
  codes_ : view m (old s).length (codes s).length=codes s

theorem Seen.lifted {s:ℕ} {T:Params d} {v:Fin d→ℕ} {m:ℤ→Bool} {C:ℕ}
    (h:Seen s T v m C) (i:ℕ):Seen s T.up (extend v i) m C:=by
  rcases h with ⟨grid,edge,a,p,w,pw,K,k,budget,room,l,r⟩
  constructor <;> simp_all only [Params.up,Term.lifted]

theorem Seen.base {s:ℕ} {T:Params d} {v:Fin d→ℕ} {m:ℤ→Bool} {C:ℕ}
    (h:Seen s T v m C):T.bank.eval v=(old s).length:=by
  simp only [Params.bank,Term.times_value,Term.plus,Term.eval,Bin.eval,h.edge,h.pw,h.axis,old,graph_length,File.edgeWidth]

def cross (T:Params d) (p:Term d):Rel d:=
  let at_ (b:Bool):=groupRead b T.up.limit T.up.limit T.up.bank T.up.axis p.up (.constant 0) (.constant 0) index
  .ex (.constant 64) (.and (at_ false) (.not (at_ true)))

theorem crosses_ (s:ℕ) (T:Params d) (p:Term d) (v:Fin d→ℕ) (m:ℤ→Bool) (C:ℕ)
    (seen:Seen s T v m C) (j:Fin (totalPackets s)) (pj:p.eval v=j.val):
    (cross T p).holds v m C↔GraphFirst.symbols s j false≠GraphFirst.symbols s j true:=by
  let z:=labels (chosenTag s);let coord:=coordinate s;let S:=GraphFirst.symbols s
  let zero:Fin (2^Scale.a s):=⟨0,Nat.two_pow_pos _⟩
  have ka:Scale.a s≤2^Scale.a s:=Nat.lt_two_pow_self.le
  have pair_ (q:Fin 64) (row:Bool):
      (groupRead row T.up.limit T.up.limit T.up.bank T.up.axis p.up (.constant 0) (.constant 0) index).holds (extend v q.val) m C
        ↔ S j row=q:=by
    let h:=seen.lifted q.val
    apply (group_ row _ _ _ _ _ _ _ _ _ m C z j coord zero q h.grid h.axis ((Term.lifted ..).trans pj)
      rfl rfl (index_value ..) ?_ ?_ ?_).trans
    · cases row <;> rfl
    · rw [show T.up.limit.eval (extend v q.val)=T.limit.eval v from Term.lifted ..]
      have h:=seen.budgets;change max (max 64 (Scale.a s)) 0≤_;omega
    · rw [h.base];change (old s).length+(codes s).length≤C;simpa only [bytes,List.length_append] using seen.room
    · rw [h.base];exact seen.codes_
  change (∃q<64, _ ∧ ¬_)↔_
  constructor
  · rintro ⟨q,h,l,r⟩ equal
    apply r;apply (pair_ ⟨q,h⟩ true).mpr
    exact equal.symm.trans ((pair_ ⟨q,h⟩ false).mp l)
  · intro neq
    let q:=S j false
    exact ⟨q.val,q.isLt,(pair_ q false).mpr rfl,fun bad=>neq ((pair_ q true).mp bad).symm⟩

def slotRule (row:Bool) (T:Params d) (x:Term d):Rel d:=
  if row then .or (.and (.not (magnitudeBit T.limit T.limit (.constant 0) x)) (.pure_ (less x ((.constant 2:Term d).times T.choice))))
    (.pure_ (.eq x (.constant 1))) else .pure_ (.eq x (.constant 2))

theorem rule_ (s:ℕ) (T:Params d) (x:Term d) (v:Fin d→ℕ) (m:ℤ→Bool) (C:ℕ)
    (seen:Seen s T v m C) (i:Fin (2^Scale.a s)) (xi:x.eval v=i.val) (row:Bool):
    (slotRule row T x).holds v m C↔(if row then (i.val%2=0 ∧ i.val<2*Scale.k s) ∨ i.val=1 else i.val=2):=by
  have small:x.eval v≤T.limit.eval v:=by have h:=seen.budgets;have:=i.isLt;omega
  have digit:=at_magnitude T.limit T.limit (.constant 0) x v m C seen.grid (Nat.zero_le _) small
  have parity:i.val.testBit 0=true↔i.val%2=1:=by
    rw [Nat.testBit_eq_decide_div_mod_eq];simp
  cases row with
  | false=>change x.eval v=2↔_;rw [xi];rfl
  | true=>
    change (¬(magnitudeBit T.limit T.limit (.constant 0) x).holds v m C ∧ (less ..).holds v ∨ x.eval v=1)↔_
    rw [digit,less_,Term.times_value,xi,seen.choice]
    change (¬i.val.testBit 0=true∧i.val<2*Scale.k s ∨ i.val=1)↔_
    rw [parity];change (¬i.val%2=1 ∧ i.val<2*Scale.k s ∨ i.val=1)↔((i.val%2=0 ∧ i.val<2*Scale.k s) ∨ i.val=1);omega

def hit (row:Bool) (T:Params d) (e p x:Term d):Rel d:=
  .and (edgeRead .present T.limit T.limit (.constant 0) T.packWidth T.axis e p x) (.and (cross T p) (slotRule row T x))
def flag (row:Bool) (T:Params d) (e:Term d):Rel d:=
  .ex T.packs (.ex T.up.slots (hit row T.up.up e.up.up index.up index))

theorem hit_ (s:ℕ) (T:Params d) (e p x:Term d) (v:Fin d→ℕ) (m:ℤ→Bool) (C:ℕ)
    (seen:Seen s T v m C) (j:Fin (Scale.edges s)) (P:Fin (totalPackets s)) (i:Fin (2^Scale.a s))
    (ej:e.eval v=j.val) (pi:p.eval v=P.val) (xi:x.eval v=i.val) (row:Bool):
    (hit row T e p x).holds v m C↔positions s j=(P,i) ∧
      (if row then rowAt _ (Scale.k s) (GraphFirst.symbols s) P i else colAt _ (Scale.k s) (GraphFirst.symbols s) P i)=true:=by
  let loc:=placement (chosenTag s)
  have out:=read_edge .present T.limit T.limit (.constant 0) T.packWidth T.axis e p x v m C loc (fun _=>false) (fun _=>false)
    j P i seen.grid seen.pw seen.axis ej pi xi
  have ko:2<2^Scale.a s:=by
    have h:=Scale.pos_a s;have g:=Scale.scaled s;change 2<Scale.side s;omega
  have lim:=seen.budgets
  have aFit:Scale.a s≤2^Scale.a s:=Nat.lt_two_pow_self.le
  have pFit:(totalPackets s).size≤totalPackets s:=Nat.size_le.mpr Nat.lt_two_pow_self
  have avail:max (max (totalPackets s).size (Scale.a s)) (max P.val i.val)≤T.limit.eval v:=by have:=P.isLt;have:=i.isLt;omega
  have room_:(old s).length≤C:=by have h:=seen.room;unfold bytes at h;rw [List.length_append] at h;omega
  have real_:=(out avail (by change 0+(old s).length≤C;omega) seen.old_).trans (and_iff_left rfl)
  change ((edgeRead ..).holds v m C ∧ (cross T p).holds v m C ∧ (slotRule row T x).holds v m C)↔_
  rw [real_,crosses_ _ _ _ _ _ _ seen P pi,rule_ _ _ _ _ _ _ seen i xi]
  change (positions s j=(P,i)∧_)↔_
  cases row <;> simp only [Bool.false_eq_true,if_false,if_true,row_formula _ _ ko,col_formula,decide_eq_true_eq]

theorem flag_ (s:ℕ) (T:Params d) (e:Term d) (v:Fin d→ℕ) (m:ℤ→Bool) (C:ℕ)
    (seen:Seen s T v m C) (j:Fin (Scale.edges s)) (ej:e.eval v=j.val) (row:Bool):
    (flag row T e).holds v m C↔(if row then rowSpin s j else colSpin s j)=true:=by
  let pos:=positions s j
  have each (p:Fin (totalPackets s)) (i:Fin (2^Scale.a s)): _ :=
    hit_ s T.up.up e.up.up index.up index (extend (extend v p.val) i.val) m C ((seen.lifted p.val).lifted i.val) j p i
      (by simpa only [Term.lifted] using ej) (by rw [Term.lifted,index_value]) (index_value ..) row
  change (∃p<T.packs.eval v,∃i<T.up.slots.eval (extend v p),_)↔_
  rw [seen.packet]
  constructor
  · rintro ⟨p,hp,i,hi,ok⟩
    have ii:i<2^Scale.a s:=(seen.lifted p).slots ▸ hi
    obtain ⟨eq,bit⟩:=(each ⟨p,hp⟩ ⟨i,ii⟩).mp ok
    cases row <;> simpa only [rowSpin,colSpin,eq] using bit
  · intro yes
    refine ⟨pos.1.val,pos.1.isLt,pos.2.val,(by rw [(seen.lifted _).slots];exact pos.2.isLt),(each pos.1 pos.2).mpr ⟨rfl,?_⟩⟩
    exact yes

end Paper7.NativeMersenne.GraphFirst.PinFile
#print axioms Paper7.NativeMersenne.GraphFirst.PinFile.flag_
