import Paper7.NormalBarrierQuotientWalshBanks
import Paper7.NormalBarrierQuotientWalshMidpoint
import Paper7.WordMultiTapeOpenRewind

/-! Composition on the physical tapes used by successive Walsh stages.
The entry and final configurations specify every cell and every head. -/
namespace Paper7.NormalBarrier.QuotientRecovery.WalshTape.Files
open WordSimulation.MultiTape WordSimulation.MultiTape.Streaming

structure Layout where
  heads : Fin 3 → ℤ
  words : Fin 3 → List Digit
def media (s : Layout) (ctrl : Fin q → Bool) : Config q 3 4 :=
  ⟨ctrl,s.heads,fun i z => symbol.put (sym none (s.words i) z)⟩
structure Routine where
  q : ℕ
  machine : Machine q 3 4
  entry_ : Fin q → Bool
  exit_ : Fin q → Bool
def Runs (m : Routine) (s d : Layout) (price : ℕ) : Prop :=
  ∃ t ≤ price, run m.machine (media s m.entry_) t = media d m.exit_ ∧
    m.machine.table[code (read (media d m.exit_))] = none

def seq (m n : Routine) : Routine :=
  ⟨_,Sequential.machine m.machine n.machine n.entry_,
    Sequential.registers false m.entry_ n.entry_,Sequential.registers true m.exit_ n.exit_⟩
theorem both {m n : Routine} {s t u : Layout} {a b : ℕ} (h : Runs m s t a) (k : Runs n t u b) :
    Runs (seq m n) s u (a+1+b) := by
  obtain ⟨v,hv,left,halt₁⟩ := h
  obtain ⟨w,hw,right,halt₂⟩ := k
  have stop_ : m.machine.table[code (read (run m.machine (media s m.entry_) v))] = none := by
    rw [left]; exact halt₁
  obtain ⟨j,billed,path⟩ := Sequential.execute_by m.machine n.machine n.entry_ n.entry_ (media s m.entry_) v w stop_
  rw [left] at path
  change run (seq m n).machine (media s (seq m n).entry_) j =
    Sequential.rightState m.exit_ (run n.machine (media t n.entry_) w) at path
  rw [right] at path
  exact ⟨j,by omega,path,
    (Sequential.right_stopped m.machine n.machine n.entry_ m.exit_ (media u n.exit_)).mpr halt₂⟩

def live (bs : List Digit) := ∀ d ∈ bs, d.isSome = true
def home (i : Fin 3) : Routine :=
  ⟨2,RewindWindow.machine i (fun v => !(v 2)),RewindWindow.glyph .skip,RewindWindow.glyph .done⟩
def atOrigin (s : Layout) (i : Fin 3) : Layout :=
  ⟨fun j => if j=i then 0 else s.heads j,s.words⟩
theorem noBlank (d : Digit) : (symbol.put d) 2 = d.isSome := by cases d <;> rfl
theorem rewound (i : Fin 3) (s : Layout) (n : ℕ) (here : s.heads i = n)
    (room : n ≤ (s.words i).length) (occupied : live (s.words i)) :
    Runs (home i) s (atOrigin s i) (n+2) := by
  let C := media s (RewindWindow.glyph .skip)
  have forward (j : ℕ) (hj : j<n) : (!(C.tape i (j:ℕ) 2))=false := by
    have bound := hj.trans_le room
    have on := occupied _ (List.getElem_mem bound)
    change (!(symbol.put (sym none (s.words i) j) 2))=false
    rw [noBlank]
    simp only [sym,if_neg (Int.not_lt.mpr (Int.natCast_nonneg j)),Int.toNat_natCast,
      List.getElem?_eq_getElem bound,Option.getD_some,on,Bool.not_true]
  have start : (!(C.tape i (-1) 2))=true := rfl
  obtain ⟨eq_,halt⟩ := RewindWindow.open_recover C i (fun v => !(v 2)) n here forward start
  rw [eq_] at halt
  exact ⟨n+2,le_rfl,eq_,halt⟩

def dup (xs : List Digit) : Layout := ⟨fun _ => 0,Interpreter.pick xs xs []⟩
def single_ (xs : List Digit) : Layout := ⟨fun _ => 0,Interpreter.pick xs [] []⟩
def bank (src : Fin 3) : Routine :=
  ⟨2,Banks.machine_ src,Banks.ctrl.put .write,Banks.ctrl.put .finished⟩
theorem install (fs : Fin 3 → List Digit) (src : Fin 3)
    (room : ∀ i, (fs i).length ≤ (fs src).length) (occupied : live (fs src)) :
    Runs (bank src) ⟨fun _ => 0,fs⟩ (dup (fs src)) (2*(fs src).length+2) := by
  obtain ⟨run_,halt⟩ := Banks.physical fs src room occupied
  have finish : Banks.frame .finished 0 (Banks.filled (fs src)) = media (dup (fs src)) (bank src).exit_ := by
    apply Config.mk.injEq .. |>.mpr
    refine ⟨rfl,rfl,?_⟩
    funext i z k
    fin_cases i
    · rfl
    · rfl
    · change symbol.put none k = symbol.put (sym none [] z) k
      simp [sym]
  rw [finish] at run_ halt
  exact ⟨_,le_rfl,run_,halt⟩

def clone : Routine := bank 0
theorem cloned (xs : List Digit) (occupied : live xs) :
    Runs clone (single_ xs) (dup xs) (2*xs.length+2) :=
  install (Interpreter.pick xs [] []) 0 (by intro i; fin_cases i <;> simp [Interpreter.pick]) occupied

end Paper7.NormalBarrier.QuotientRecovery.WalshTape.Files

#print axioms Paper7.NormalBarrier.QuotientRecovery.WalshTape.Files.both
#print axioms Paper7.NormalBarrier.QuotientRecovery.WalshTape.Files.rewound
#print axioms Paper7.NormalBarrier.QuotientRecovery.WalshTape.Files.install
