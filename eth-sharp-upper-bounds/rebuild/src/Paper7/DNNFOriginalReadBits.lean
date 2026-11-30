import Paper7.DNNFOriginalBitProjection
import Paper7.DNNFOriginalSourceFile

/-! Forward reading of the ordinary source grammar. A bit read/copy, a
grammar-tag test and a list constructor each contribute to the returned
work. Identifier range checks are concrete binary comparator circuits. -/
namespace Paper7.DNNF.OrdinarySource.ReadBits
open BitStream WordSimulation OrdinaryFile.Writer

structure Result (α : Type) where
  out : Option α
  work : ℕ

def Result.bind (r : Result α) (f : α→Result β) : Result β :=
  match r.out with
  | none => ⟨none,r.work⟩
  | some x => let s := f x; ⟨s.out,r.work+s.work⟩

def Result.map (r : Result α) (f : α→β) (price : ℕ) : Result β :=
  ⟨r.out.map f,r.work+price⟩

abbrev Reader (α : Type) := Tape → Result (α × Tape)

def pull : (a : ℕ) → Reader (Word a)
  | 0,xs => ⟨some (Fin.elim0,xs),0⟩
  | _+1,[] => ⟨none,1⟩
  | a+1,b::xs => (pull a xs).map (fun (v,tail) => (Fin.cases b v,tail)) 2

theorem pull_put (a : ℕ) (v : Word a) (tail : Tape) :
    pull a (List.ofFn v ++ tail) = ⟨some (v,tail),2*a⟩ := by
  induction a with
  | zero =>
    have e : v=Fin.elim0 := funext (fun j => Fin.elim0 j)
    subst v
    rfl
  | succ a ih =>
    rw [List.ofFn_succ,List.cons_append,pull,ih]
    have e : Fin.cases (v 0) (fun i => v i.succ) = v := funext (Fin.cases rfl (fun _ => rfl))
    simp [Result.map,e,Nat.mul_succ]

theorem threshold_word (a m : ℕ) (v : Word a) :
    (threshold a m id).run v () = decide ((bitWord v).toNat<m) :=
  threshold_value a m (bitWord v).toNat id v (bitWord v).isLt (fun j => (bitWord_digit v j).symm)

def readName (m : ℕ) : Reader (Fin m) := fun tape =>
  (pull (addressWidth m) tape).bind (fun (v,tail) =>
    let cmp := threshold _ m id
    if h : cmp.run v () = true then
      ⟨some (⟨(bitWord v).toNat,decide_eq_true_eq.mp ((threshold_word _ m v).symm.trans h)⟩,tail),cmp.gates+1⟩
    else ⟨none,cmp.gates+1⟩)

theorem name_put (m : ℕ) (x : Fin m) (tail : Tape) :
    (readName m ((address m).put x tail)).out = some (x,tail) ∧
    (readName m ((address m).put x tail)).work ≤ 10*addressWidth m+4 := by
  let a := addressWidth m
  let v := addressBits x
  have source : (address m).put x tail = List.ofFn v++tail := (digits_low a x.val tail).symm
  have num : (bitWord v).toNat = x.val := by
    have fit := x.isLt.trans_le (Nat.le_pow_clog (by decide : 1<2) m)
    have W : bitWord v = BitVec.ofNatLT x.val fit := by
      apply BitVec.eq_of_getLsbD_eq
      intro j hj
      exact bitWord_digit v ⟨j,hj⟩
    rw [W,BitVec.toNat_ofNatLT]
  have ok : (threshold a m id).run v () = true := by rw [threshold_word,num]; exact decide_eq_true x.isLt
  change (threshold (addressWidth m) m id).run v () = true at ok
  rw [source]
  simp only [readName,pull_put,Result.bind,dif_pos ok]
  constructor
  · exact congrArg (fun z : Fin m => some (z,tail)) (Fin.ext num)
  · have C := threshold_cost (addressWidth m) m (id : Fin (addressWidth m)→Fin (addressWidth m))
    omega

def flag : Reader Bool
  | [] => ⟨none,1⟩
  | b::xs => ⟨some (b,xs),1⟩

def readPair (r : Reader α) (s : Reader β) : Reader (α×β) := fun tape =>
  (r tape).bind (fun (x,ys) => (s ys).map (fun (y,zs) => ((x,y),zs)) 1)

def series (r : Reader α) : ℕ → Reader (List α)
  | _,[] => ⟨none,1⟩
  | _,false::xs => ⟨some ([],xs),1⟩
  | 0,true::_ => ⟨none,1⟩
  | h+1,true::xs => (r xs).bind (fun (x,ys) => (series r h ys).map (fun (xs,tail) => (x::xs,tail)) 2)

def Good (r : Reader α) (c : Codec α) (x : α) (price : ℕ) := ∀ tail,
  (r (c.put x tail)).out=some (x,tail) ∧ (r (c.put x tail)).work≤price

theorem good_pair (r : Reader α) (s : Reader β) (c : Codec α) (d : Codec β)
    (x : α) (y : β) (P Q : ℕ) (hx : Good r c x P) (hy : Good s d y Q) :
    Good (readPair r s) (c.pair d) (x,y) (P+Q+1) := by
  intro tail
  obtain ⟨xr,xc⟩ := hx (d.put y tail)
  obtain ⟨yr,yc⟩ := hy tail
  simp only [readPair,Codec.pair,Result.bind,xr,Result.map,yr,Option.map_some]
  exact ⟨trivial,by omega⟩

theorem good_series (r : Reader α) (c : Codec α) (xs : List α) (fuel C : ℕ)
    (enough : xs.length≤fuel) (each : ∀ x∈xs,Good r c x (C*(c.size x+1))) :
    Good (series r fuel) (sequence c) xs ((C+2)*listSize c xs) := by
  intro tail
  induction xs generalizing fuel with
  | nil =>
    cases fuel <;> exact ⟨rfl,by change 1≤(C+2)*1; omega⟩
  | cons x xs ih =>
    cases fuel with
    | zero => simp at enough
    | succ fuel =>
      obtain ⟨xr,xc⟩ := each x List.mem_cons_self (putList c xs tail)
      obtain ⟨rr,rc⟩ := ih fuel (by simpa using enough) (fun y hy => each y (List.mem_cons_of_mem _ hy))
      change (series r (fuel+1) (true::c.put x (putList c xs tail))).out = _ ∧ _
      change (series r fuel (putList c xs tail)).out = _ at rr
      change (series r fuel (putList c xs tail)).work ≤ _ at rc
      change _ ∧ (series r (fuel+1) (true::c.put x (putList c xs tail))).work ≤ _
      simp only [series,Result.bind,xr,Result.map,rr,Option.map_some,true_and,listSize]
      nlinarith

end Paper7.DNNF.OrdinarySource.ReadBits
#print axioms Paper7.DNNF.OrdinarySource.ReadBits.name_put
#print axioms Paper7.DNNF.OrdinarySource.ReadBits.good_series
