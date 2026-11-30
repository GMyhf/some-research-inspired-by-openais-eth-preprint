import Paper7.CircuitLanguageExplicitInterpret
import Paper7.CircuitLanguageExplicitRead

namespace Paper7.CircuitLanguages.Preparation.ExplicitFile
open CircuitEncoding NativeBinary ExplicitGate

def source (raw : ℤ→Bool) (g B first_ i : ℕ):=fetch raw (offset first_ g i B) B

theorem state (raw : ℤ→Bool) (w g B base y first_ : ℕ)
    (pair_ : y+w≤base) (table_ : first_+g*(6+2*B)≤base) (i : ℕ) (valid : i≤g):
    State w i y base (ResidueSlices.rawBits raw y w) (trial w g B base y first_ raw i)
      (decode w (source raw g B first_) i):=by
  induction i with
  | zero=>exact ⟨fun _=>rfl,rfl,fun _ _ j=>j.elim0⟩
  | succ i ih=>
    let m:=trial w g B base y first_ raw i
    let a:=offset first_ g i B
    have reading : fetch m a B=source raw g B first_ i:=fetch_stable raw m base a B
        (original_prefix w g B base y first_ raw i) ((span first_ g i B (by omega)).trans table_)
    have prev:=updated w i base y a B _ m _ (ih (by omega)) pair_
    change State _ _ _ _ _ _ (do let p←decode w (source raw g B first_) i;let op←(fetch m a B).build w i;return .push p op) at prev
    rw [reading] at prev
    exact prev

theorem read_table (raw : ℤ→Bool) (w g B first_ : ℕ) (j : ℕ) (cap : j≤g) (tail : List Bool):
    let row:=6+2*B
    Code.readBlock w B j (view raw (first_+(g-j)*row) (j*row)++tail)=
      (decode w (source raw g B first_) j).map (fun p=>(p,tail)):=by
  let row:=6+2*B
  induction j generalizing tail with
  | zero=>simp only [Nat.zero_mul,view,List.nil_append,Code.readBlock,decode,Option.map_some]
  | succ j ih=>
    let a:=first_+(g-(j+1))*row
    have shift:a+row=first_+(g-j)*row:=by
      have d:g-j=(g-(j+1))+1:=by omega
      rw [d,Nat.succ_mul];unfold a;omega
    change Code.readBlock w B (j+1) (view raw a ((j+1)*row)++tail)=_
    rw [show (j+1)*row=row+j*row by ring,view_append,List.append_assoc,Code.readBlock,read_one,shift]
    have h:=ih (by omega) tail
    have loc:fetch raw a B=source raw g B first_ j:=rfl
    rw [loc]
    cases hd:(source raw g B first_ j).build w j with
    | none=>
      simp only [decode,hd,Option.map_none,Option.bind_eq_bind,Option.bind_none]
      cases decode w (source raw g B first_) j <;> rfl
    | some op=>
      simp only [decode,hd,Option.map_some,Option.bind_eq_bind,Option.bind_some]
      rw [h];cases decode w (source raw g B first_) j <;>rfl

end Paper7.CircuitLanguages.Preparation.ExplicitFile
#print axioms Paper7.CircuitLanguages.Preparation.ExplicitFile.state
#print axioms Paper7.CircuitLanguages.Preparation.ExplicitFile.read_table

