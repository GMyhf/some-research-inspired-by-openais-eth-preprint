import Paper7.WeightedRawBuild

/-! A sequential decoder of the original weighted input file, instrumented at
each actual bit, binary-field operation, constructor, and control transition.
The bound counts operations on binary fields. The separate width certificate
charges their bit implementation; it never assigns unit cost to huge scalars.
-/

namespace Paper7.WeightedRaw.Reader
open BitStream DefinitionalCNF

abbrev Run (A : Type) := Option (A × Tape) × ℕ

def bind {A B : Type} (a : Run A) (f : A → Tape → Run B) : Run B :=
  match a.1 with
  | none => (none,a.2+1)
  | some (x,t) => let b := f x t; (b.1,a.2+b.2+1)

def map {A B : Type} (a : Run A) (f : A → B) : Run B :=
  (a.1.map (fun p => (f p.1,p.2)),a.2+1)

def bit : Tape → Run Bool
  | [] => (none,1)
  | b::xs => (some (b,xs),1)

def binary : ℕ → Tape → Run ℕ
  | 0,xs => (some (0,xs),1)
  | _+1,[] => (none,1)
  | n+1,b::xs =>
    let t := binary n xs
    (t.1.map (fun p => (digit b+2*p.1,p.2)),t.2+4)

theorem binary_value (n : ℕ) (xs : Tape) : (binary n xs).1 = readLow n xs := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih =>
    cases xs with
    | nil => rfl
    | cons b xs =>
      simp only [binary,readLow,ih]
      cases readLow n xs <;> rfl

theorem binary_work (n x : ℕ) (tail : Tape) : (binary n (low n x tail)).2 = 4*n+1 := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    simp only [low,binary,ih,Nat.mul_add,Nat.mul_one]

theorem binary_ok (n x : ℕ) (h : x<2^n) (tail : Tape) :
    binary n (low n x tail) = (some (x,tail),4*n+1) := by
  apply Prod.ext
  · rw [binary_value,low_inverse _ _ h]
  · exact binary_work n x tail

def unary : Tape → Run ℕ
  | [] => (none,1)
  | false::xs => (some (0,xs),1)
  | true::xs =>
    let t := unary xs
    (t.1.map (fun p => (p.1+1,p.2)),t.2+3)

theorem unary_ok (n : ℕ) (tail : Tape) :
    unary (BitStream.unary n tail) = (some (n,tail),3*n+1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [BitStream.unary,unary,ih,Option.map_some,Nat.mul_add,Nat.mul_one]

def header (xs : Tape) : Run ℕ := bind (unary xs) binary

theorem header_ok (n : ℕ) (tail : Tape) :
    header (BitStream.header.put n tail) = (some (n,tail),7*addressWidth (n+1)+3) := by
  have bound : n < 2^addressWidth (n+1) :=
    (Nat.lt_succ_self n).trans_le (Nat.le_pow_clog (by decide) _)
  simp only [header,BitStream.header,unary_ok,bind,binary_ok _ _ bound]
  congr 1
  omega

def word : (n : ℕ) → Tape → Run (Fin n → Bool)
  | 0,xs => (some (Fin.elim0,xs),1)
  | _+1,[] => (none,1)
  | n+1,b::xs =>
    let t := word n xs
    (t.1.map (fun p => (Fin.cases b p.1,p.2)),t.2+2)

theorem word_ok (n : ℕ) (v : Fin n → Bool) (tail : Tape) :
    word n ((vector Codec.flag n).put v tail) = (some (v,tail),2*n+1) := by
  rw [Build.vector_bits]
  induction n with
  | zero =>
    have h : v = Fin.elim0 := funext (fun i => i.elim0)
    rw [h]; rfl
  | succ n ih =>
    rw [List.ofFn_succ]
    change (word (n+1) (v 0::(List.ofFn (fun i => v i.succ)++tail))) = _
    rw [word,ih]
    simp only [Option.map_some]
    have h : Fin.cases (v 0) (fun i => v i.succ) = v :=
      funext (Fin.cases rfl (fun _ => rfl))
    rw [h]
    congr 1

def row (xs : Tape) : Run Row :=
  bind (header xs) (fun n rest =>
    bind (word n rest) (fun a rest' =>
      map (word n rest') (fun b => (⟨n,(a,b)⟩ : Row))))

theorem row_ok (a : Row) (tail : Tape) :
    row (WeightedRaw.row.put a tail) =
      (some (a,tail),7*addressWidth (a.1+1)+4*a.1+8) := by
  rcases a with ⟨n,a,b⟩
  change row (BitStream.header.put n ((vector Codec.flag n).put a
    ((vector Codec.flag n).put b tail))) = _
  simp only [row,header_ok,bind,word_ok,map,Option.map_some]
  congr 1
  omega

def Good {A : Type} (c : Codec A) (read : Tape → Run A) (C : ℕ) : Prop :=
  ∀a tail, ∃t, read (c.put a tail) = (some (a,tail),t) ∧ t ≤ C*c.size a

def Within {A : Type} (c : Codec A) (read : Tape → Run A) (C : ℕ) : Prop :=
  ∀N a tail, c.size a+tail.length≤N →
    ∃t, read (c.put a tail) = (some (a,tail),t) ∧ t ≤ C*c.size a*(N+1)

theorem good_within {A : Type} (c : Codec A) (read : Tape → Run A) (C : ℕ)
    (good : Good c read C) : Within c read C := by
  intro N a tail _
  obtain ⟨t,ht,hb⟩ := good a tail
  refine ⟨t,ht,hb.trans ?_⟩
  exact Nat.le_mul_of_pos_right _ (Nat.succ_pos N)

theorem row_good : Good WeightedRaw.row row 8 := by
  intro a tail
  refine ⟨_,row_ok a tail,?_⟩
  rw [row_size]
  omega

def list {A : Type} (read : Tape → Run A) : ℕ → Tape → Run (List A)
  | _,[] => (none,1)
  | _,false::xs => (some ([],xs),1)
  | 0,true::_ => (none,1)
  | n+1,true::xs =>
    let a := read xs
    match a.1 with
    | none => (none,a.2+1)
    | some (v,rest) =>
      let b := list read n rest
      (b.1.map (fun p => (v::p.1,p.2)),a.2+b.2+2)

theorem list_ok {A : Type} (c : Codec A) (read : Tape → Run A) (C : ℕ)
    (good : Within c read C) (N : ℕ) (as : List A) (tail : Tape)
    (cap : listSize c as+tail.length≤N) (n : ℕ) (fuel : as.length≤n) :
    ∃t, list read n (putList c as tail) = (some (as,tail),t) ∧
      t ≤ (C+2)*listSize c as*(N+1) := by
  induction as generalizing n with
  | nil =>
    refine ⟨1,?_,?_⟩
    · cases n <;> rfl
    · simp only [listSize,Nat.mul_one]; nlinarith
  | cons a as ih =>
    cases n with
    | zero => simp at fuel
    | succ n =>
      have left : c.size a+(putList c as tail).length≤N := by
        rw [list_length]; change 1+c.size a+listSize c as+tail.length≤N at cap; omega
      have right : listSize c as+tail.length≤N := by
        change 1+c.size a+listSize c as+tail.length≤N at cap; omega
      obtain ⟨x,hx,bx⟩ := good N a (putList c as tail) left
      obtain ⟨y,hy,by_⟩ := ih right n (by simpa using fuel)
      refine ⟨x+y+2,?_,?_⟩
      · simp only [putList,list,hx,hy,Option.map_some]
      · simp only [listSize]
        nlinarith [Nat.zero_le (c.size a*(N+1))]

def sequence {A : Type} (read : Tape → Run A) (xs : Tape) : Run (List A) :=
  let a := list read xs.length xs
  (a.1,a.2+xs.length+1)

theorem sequence_good {A : Type} (c : Codec A) (read : Tape → Run A) (C : ℕ)
    (good : Within c read C) : Within (BitStream.sequence c) (sequence read) (C+3) := by
  intro N as tail cap
  have fuel : as.length≤(putList c as tail).length := by
    rw [list_length]; have h := list_height c as; omega
  obtain ⟨t,ht,hb⟩ := list_ok c read C good N as tail cap _ fuel
  refine ⟨t+(putList c as tail).length+1,?_,?_⟩
  · change sequence read (putList c as tail) = _
    rw [sequence,ht]
  · change _ ≤ (C+3)*listSize c as*(N+1)
    rw [list_length]
    have h := list_height c as
    change listSize c as+tail.length≤N at cap
    nlinarith

def literal (r : ℕ) (xs : Tape) : Run (Literal (Fin r)) :=
  bind (binary (addressWidth r) xs) (fun v rest =>
    if h:v<r then
      let b := map (bit rest) (fun sign => ((⟨v,h⟩ : Fin r),sign))
      (b.1,b.2+1)
    else (none,1))

theorem literal_good (r : ℕ) : Good ((address r).pair Codec.flag) (literal r) 8 := by
  intro a tail
  have room : a.1.val < 2^addressWidth r := a.1.isLt.trans_le (Nat.le_pow_clog (by decide) _)
  change ∃t, literal r (low (addressWidth r) a.1.val (a.2::tail)) = _ ∧ _
  refine ⟨4*addressWidth r+5,?_,?_⟩
  · simp only [literal,binary_ok _ _ room,bind,dif_pos a.1.isLt,map,bit,Option.map_some]
  · change 4*addressWidth r+5 ≤ 8*(addressWidth r+1)
    omega

def formula (r : ℕ) : Tape → Run (CNF (Fin r)) := sequence (sequence (literal r))

theorem formula_good (r : ℕ) : Within (BitStream.formula (address r)) (formula r) 14 :=
  sequence_good _ _ 11 (sequence_good _ _ 8 (good_within _ _ 8 (literal_good r)))

def input (xs : Tape) : Run Input :=
  bind (sequence row xs) (fun ws rest => map (formula ws.length rest) (fun F => (⟨ws,F⟩ : Input)))

theorem input_good : Within file input 16 := by
  intro N p tail cap
  have left : (BitStream.sequence WeightedRaw.row).size p.1+
      ((BitStream.formula (address p.1.length)).put p.2 tail).length≤N := by
    rw [Codec.length_put]
    change (BitStream.sequence WeightedRaw.row).size p.1+
      (BitStream.formula (address p.1.length)).size p.2+tail.length≤N at cap
    omega
  have right : (BitStream.formula (address p.1.length)).size p.2+tail.length≤N := by
    change (BitStream.sequence WeightedRaw.row).size p.1+
      (BitStream.formula (address p.1.length)).size p.2+tail.length≤N at cap
    omega
  obtain ⟨a,ha,ba⟩ := sequence_good WeightedRaw.row row 8 (good_within _ _ 8 row_good) N p.1
    ((BitStream.formula (address p.1.length)).put p.2 tail) left
  obtain ⟨b,hb,bb⟩ := formula_good p.1.length N p.2 tail right
  refine ⟨a+b+2,?_,?_⟩
  · change input ((BitStream.sequence WeightedRaw.row).put p.1
      ((BitStream.formula (address p.1.length)).put p.2 tail)) = _
    simp only [input,ha,bind,hb,map,Option.map_some]
    congr 1
  · change a+b+2 ≤ 16*((BitStream.sequence WeightedRaw.row).size p.1+
      (BitStream.formula (address p.1.length)).size p.2)*(N+1)
    have h : 1 ≤ (BitStream.sequence WeightedRaw.row).size p.1 := by
      have h' := list_height WeightedRaw.row p.1
      change 1 ≤ listSize WeightedRaw.row p.1
      omega
    nlinarith

theorem original (p : Input) :
    (input (file.bits p)).1 = some (p,[]) ∧
    (input (file.bits p)).2 ≤ 16*(file.bits p).length*((file.bits p).length+1) := by
  obtain ⟨t,ht,hb⟩ := input_good (file.bits p).length p [] (by rw [Codec.bit_length]; simp)
  change input (file.bits p) = _ at ht
  rw [Codec.bit_length] at hb
  rw [ht,Codec.bit_length]
  exact ⟨rfl,hb⟩

end Paper7.WeightedRaw.Reader
#print axioms Paper7.WeightedRaw.Reader.original
