import Paper7.FinitePrecisionParityCircuit
import Paper7.FinitePrecisionPathPrices

/-! An actual fixed sequence of typed arithmetic circuits and legal
halvings. One shared parity register supplies each output and the next
remainder. The lower bound allows arbitrary unit inverses and degrees. -/

namespace Paper7.FinitePrecision.ParityCircuit

open Paper7.TreeDescent

def width (w:ℕ) : ℕ→ℕ
  | 0 => w
  | j+1 => 1+width w j

theorem width_eq (w j:ℕ) : width w j=w+j := by
  induction j with
  | zero=>rfl
  | succ j ih=>simp only [width,ih];omega

noncomputable def digit (w:ℕ) : (j:ℕ)→Word (width w j)→Word w
  | 0,x => parity w x
  | j+1,x => digit w j (next (width w j) x)

theorem digit_correct (w j n:ℕ) :
    digit w j (n:Word (width w j))=((n.testBit j).toNat:Word w) := by
  induction j generalizing n with
  | zero => simp only [digit,parity_nat,Nat.toNat_testBit,pow_zero,Nat.div_one]
  | succ j ih =>
    rw [digit,(next_correct _ n).2,ih,Nat.toNat_testBit,Nat.toNat_testBit]
    simp only [Nat.div_div_eq_div_mul,pow_succ,Nat.mul_comm 2]

noncomputable def unpack (w:ℕ) : (j:ℕ)→Word (width w j)→List (Word w)
  | 0,x => [parity w x]
  | j+1,x =>
    let e:=parity (1+width w j) x
    let z:Word (1+width w j):=x
    let q:=publicShift (width w j) 1 (z-e)
    narrow (show w≤1+width w j by rw [width_eq];omega) e :: unpack w j q

theorem unpack_correct (w j n:ℕ) :
    unpack w j (n:Word (width w j))=
      (List.range (j+1)).map (fun i=>((n.testBit i).toNat:Word w)) := by
  induction j generalizing n with
  | zero => rw [unpack,parity_nat];change [((n%2:ℕ):Word w)]=[((n.testBit 0).toNat:Word w)]
            simp only [Nat.toNat_testBit,pow_zero,Nat.div_one]
  | succ j ih =>
    rw [unpack]
    change narrow _ (parity _ (n:Word (1+width w j))) ::
      unpack w j (next (width w j) (n:Word (1+width w j)))=_
    rw [(next_correct _ n).2,ih,parity_nat,List.range_succ_eq_map (n:=j+1)]
    simp only [List.map_cons,List.map_map,Function.comp_def,map_natCast,Nat.toNat_testBit,
      pow_zero,Nat.div_one,Nat.div_div_eq_div_mul,pow_succ,Nat.mul_comm 2]

/-- Both digit and the packed output list execute the same sequence of
non-free operations. Each nonfinal stage charges subtraction and halving. -/
def instructions (w:ℕ) : ℕ→ℕ
  | 0 => (iter (Nat.clog 2 w)).gates
  | j+1 => (iter (Nat.clog 2 (1+width w j))).gates+2+instructions w j

theorem instructions_bound (w j:ℕ) :
    instructions w j≤(j+1)*(4*Nat.clog 2 (w+j)+2) := by
  induction j with
  | zero => simp [instructions,iter_cost]
  | succ j ih =>
    rw [instructions,iter_cost,width_eq,show 1+(w+j)=w+(j+1) by omega]
    have h:=Nat.clog_mono_right 2 (show w+j≤w+(j+1) by omega)
    have h' : 4*Nat.clog 2 (w+j)+2 ≤4*Nat.clog 2 (w+(j+1))+2 := by omega
    have h'' := ih.trans (Nat.mul_le_mul_left (j+1) h')
    calc
      _ ≤ (4*Nat.clog 2 (w+(j+1))+2)+(j+1)*(4*Nat.clog 2 (w+(j+1))+2) := Nat.add_le_add_left h'' _
      _ = _ := by ring

theorem depth_le_sum (s:List ℕ) : depthOfSchedule s≤s.sum := by
  induction s with
  | nil=>exact le_refl _
  | cons a s ih=>
    have h : Nat.log 2 (a+1)<a+1 := Nat.log_lt_self 2 (Nat.succ_ne_zero a)
    simp only [depthOfSchedule,List.sum_cons];omega

theorem literal_digit_path {N j w:ℕ} (hN:2^j<N) (hw:0<w) {paths:List (List ℕ)}
    (h:ProfileGate (fun _:Unit=>N) paths w (fun x=>(digitTable N j x:Word w))) :
    ∃s∈paths,j≤s.sum := by
  obtain ⟨s,hs,hg⟩:=maximal_weight_path h
  have hp:=hg.project hw
  have h1:PathGate (fun _:Unit=>N) (depthOfSchedule s) 1 (fun x=>(digitTable N j x:Word 1)) := by
    simpa only [map_intCast] using hp
  exact ⟨s,hs,(digit_path_lower hN h1).trans (depth_le_sum s)⟩

#print axioms digit_correct
#print axioms unpack_correct
#print axioms instructions_bound
#print axioms literal_digit_path

end Paper7.FinitePrecision.ParityCircuit
