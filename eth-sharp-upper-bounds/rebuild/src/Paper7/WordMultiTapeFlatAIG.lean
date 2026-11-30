import Paper7.WordMultiTapeBooleanRecords
import Paper7.WordMemoryCNFAIG

/-! Concrete topological rows for each declaration of an actual Lean
standard-library AIG. Both inverted edges and signed output references
are retained by the numerical record compiler. -/
namespace Paper7.WordSimulation.MultiTape.Flat
open Interpreter GateClauses
open Std.Sat (AIG)

structure Sig where
  cell : ℕ
  invert : Bool

def sample (mem : ℤ→Bool) (s : Sig) := xor (mem s.cell) s.invert

def mask (f : Bool→Bool→Bool) : Fin 16 :=
  (bitWord (fun i : Fin 4=>f (i.val.testBit 1) (i.val.testBit 0))).toFin

theorem mask_value (f : Bool→Bool→Bool) (a b : Bool) : truth (mask f) a b=f a b := by
  have H (i : Fin 4) : (mask f).val.testBit i.val=f (i.val.testBit 1) (i.val.testBit 0) := bitWord_digit _ i
  cases a <;> cases b
  · exact H 0
  · exact H 1
  · exact H 2
  · exact H 3

def binaryRow (dst : ℕ) (f : Bool→Bool→Bool) (p q : Sig) : Row :=
  ⟨p.cell,q.cell,dst,mask (fun a b=>f (xor a p.invert) (xor b q.invert))⟩

def constantRow (dst : ℕ) (b : Bool) : Row := ⟨0,0,dst,mask (fun _ _=>b)⟩

def readRow (r : Row) (m : ℤ→Bool) := truth r.lut (m r.first) (m r.second)

theorem read_binary (dst : ℕ) (op : Bool→Bool→Bool) (x y : Sig) (m : ℤ→Bool) :
    readRow (binaryRow dst op x y) m=op (sample m x) (sample m y) := by
  exact mask_value (fun a b=>op (xor a x.invert) (xor b y.invert)) (m x.cell) (m y.cell)

theorem read_constant (dst : ℕ) (b : Bool) (m : ℤ→Bool) : readRow (constantRow dst b) m=b := by
  exact mask_value (fun _ _=>b) (m (0:ℤ)) (m (0:ℤ))

theorem rows_append (x y : List Row) (m : ℤ→Bool) : rows 0 m (x++y)=rows 0 (rows 0 m x) y := by
  induction x generalizing m with | nil=>rfl | cons r xs ih=>exact ih _

theorem last_write (m : ℤ→Bool) (r : Row) : writeRow 0 m r r.dst=readRow r m := by
  simp [writeRow,readRow,Function.update_apply]

theorem other_write (m : ℤ→Bool) (r : Row) (i : ℕ) (ne : i≠r.dst) : writeRow 0 m r i=m i := by
  simpa [writeRow,Function.update_apply] using (by simp [ne] : (if (i:ℤ)=(r.dst:ℤ) then readRow r m else m i)=m i)

def Above (base : ℕ) (r : List Row) := ∀p∈r,base≤p.dst
def Inside (cap : ℕ) (r : List Row) := ∀p∈r,p.first<cap ∧ p.second<cap ∧ p.dst<cap

theorem unchanged (m : ℤ→Bool) (base : ℕ) (rs : List Row) (above : Above base rs) (i : ℕ) (hi : i<base) :
    rows 0 m rs i=m i := by
  induction rs generalizing m with
  | nil=>rfl
  | cons r rs ih=>
    have gap := above r List.mem_cons_self
    exact (ih (writeRow 0 m r) (fun p h=>above p (List.mem_cons_of_mem _ h))).trans (other_write _ r i (by omega))

def aigGate {n : ℕ} (G : AIG (Fin n)) (p : Fin n→Sig) (base : ℕ) (i : Fin G.decls.size) : Row :=
  match G.decls[i.val] with
  | .false=>constantRow (base+i.val) false
  | .atom a=>binaryRow (base+i.val) (fun b _=>b) (p a) (p a)
  | .gate l r=>binaryRow (base+i.val) (· && ·) ⟨base+l.gate,l.invert⟩ ⟨base+r.gate,r.invert⟩

theorem aig_dest {n : ℕ} (G : AIG (Fin n)) (p : Fin n→Sig) (b : ℕ) (i : Fin G.decls.size) :
    (aigGate G p b i).dst=b+i.val := by unfold aigGate;split <;> rfl

theorem aig_bounds {n : ℕ} (G : AIG (Fin n)) (p : Fin n→Sig) (b : ℕ) (inputs : ∀x,(p x).cell<b) (i : Fin G.decls.size) :
    let r:=aigGate G p b i
    r.first<b+G.decls.size ∧ r.second<b+G.decls.size ∧ r.dst<b+G.decls.size := by
  have hi:=i.isLt
  unfold aigGate
  split
  · change 0<_ ∧ 0<_ ∧ b+i.val<_;omega
  next a h => have :=inputs a; change (p a).cell<_ ∧ (p a).cell<_ ∧ b+i.val<_;omega
  next l r h =>
    obtain ⟨left,right⟩:=G.hdag i.isLt h
    change b+l.gate<_ ∧ b+r.gate<_ ∧ b+i.val<_
    omega

def prefixRows {N : ℕ} (row : Fin N→Row) : (s : ℕ)→s≤N→List Row
  | 0,_=>[]
  | j+1,h=>prefixRows row j (by omega)++[row ⟨j,by omega⟩]

theorem prefix_length {N : ℕ} (row : Fin N→Row) (s : ℕ) (hs : s≤N) : (prefixRows row s hs).length=s := by
  induction s with | zero=>rfl | succ s ih=>simp [prefixRows,ih (by omega)]

theorem prefix_mem {N : ℕ} (row : Fin N→Row) (s : ℕ) (hs : s≤N) (r : Row) (hr : r∈prefixRows row s hs) :
    ∃j : Fin N,j.val<s ∧ r=row j := by
  induction s with
  | zero=>simp [prefixRows] at hr
  | succ s ih=>
    rcases List.mem_append.mp hr with old|last
    · obtain ⟨i,hi,eq⟩:=ih (by omega) old
      exact ⟨i,by omega,eq⟩
    · exact ⟨⟨s,by omega⟩,by simp,List.mem_singleton.mp last⟩

theorem aig_read {n : ℕ} (G : AIG (Fin n)) (p : Fin n→Sig) (b : ℕ) (i : Fin G.decls.size)
    (v m : ℤ→Bool) (inputs : ∀x,sample v (p x)=sample m (p x))
    (past : ∀j : Fin G.decls.size,j.val < i.val → v (b+j.val:ℕ)=aigValue G (fun x=>sample m (p x)) j) :
    readRow (aigGate G p b i) v=aigValue G (fun x=>sample m (p x)) i := by
  unfold aigValue
  rw [AIG.denote.go]
  unfold aigGate
  split
  next h=>rw [read_constant];split <;> grind
  next a h=>rw [read_binary,inputs];split <;> grind
  next l r h=>
    obtain ⟨lh,rh⟩:=G.hdag i.isLt h
    rw [read_binary]
    change (xor (v (b+l.gate:ℕ)) l.invert && xor (v (b+r.gate:ℕ)) r.invert)=_
    rw [past ⟨l.gate,lh.trans i.isLt⟩ lh,past ⟨r.gate,rh.trans i.isLt⟩ rh]
    split
    · grind
    · grind
    next left right eq=>
      obtain ⟨rfl,rfl⟩:=AIG.Decl.gate.inj (h.symm.trans eq)
      rfl

theorem aig_prefix {n : ℕ} (G : AIG (Fin n)) (p : Fin n→Sig) (b : ℕ) (fit : ∀x,(p x).cell<b) (m : ℤ→Bool)
    (s : ℕ) (hs : s≤G.decls.size) :
    ∀j : Fin G.decls.size,j.val<s → rows 0 m (prefixRows (aigGate G p b) s hs) (b+j.val:ℕ)=aigValue G (fun x=>sample m (p x)) j := by
  induction s with
  | zero=>simp
  | succ s ih=>
    intro j less
    let i : Fin G.decls.size:=⟨s,by omega⟩
    let R:=prefixRows (aigGate G p b) s (by omega)
    let old:=rows 0 m R
    have above : Above b R := by
      intro r mem
      obtain ⟨t,_,rfl⟩:=prefix_mem _ _ _ _ mem
      rw [aig_dest]
      omega
    have inEq (x) : sample old (p x)=sample m (p x) := congrArg (fun z=>xor z (p x).invert) (unchanged m b R above _ (fit x))
    rw [prefixRows,rows_append]
    change writeRow 0 old (aigGate G p b i) (b+j.val:ℕ)=_
    by_cases now : j.val=s
    · have eq : j=i := Fin.ext now
      rw [eq]
      have dst:=aig_dest G p b i
      calc
        writeRow 0 old (aigGate G p b i) (b+i.val:ℕ) = readRow (aigGate G p b i) old := by simpa only [dst] using last_write old (aigGate G p b i)
        _ = _ := ?_
      exact aig_read G p b i old m inEq (ih (by omega))
    · rw [other_write _ _ _ (by rw [aig_dest];change b+j.val≠b+s;omega)]
      exact ih (by omega) j (by omega)

end Paper7.WordSimulation.MultiTape.Flat
#print axioms Paper7.WordSimulation.MultiTape.Flat.aig_prefix
