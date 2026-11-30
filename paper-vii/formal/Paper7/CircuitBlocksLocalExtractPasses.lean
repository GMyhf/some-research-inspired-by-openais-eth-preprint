import Paper7.CircuitBlocksLocalExtractMachine
import Paper7.CircuitLanguagePairReturn
import Paper7.CircuitLanguageResidueHeaders

namespace Paper7.CircuitBlocks.Boundary.EntryExtract
open WordSimulation.MultiTape CircuitLanguages CircuitLanguages.Relativized CircuitLanguages.Relativized.Counter CircuitLanguages.Preparation NativeBinary
open QuadraticVerifier.RankReduction.Physical.Walsh

abbrev Path (C D:Config 6 3 2) (n:ℕ):=run device C n=D
theorem then_ {A B C:Config 6 3 2} {t u:ℕ} (first:Path A B t) (next:Path B C u):Path A C (t+u):=by
  change run device A (t+u)=C;rw [Sequential.run_add,first,next]

def boot (src:Cell):=state src [] 0 0 0 0 false
def header (src:Cell) (j:ℕ):=state src [] 1 (1+(j:ℤ)) j 0 true
def copy (src:Cell) (xs:List Bool) (j:ℕ):=state src (xs.take j) 2 ((xs.length:ℤ)+2+j) ((xs.length-j:ℕ):ℤ) j true
def returning (src:Cell) (xs:List Bool) (j:ℤ):=state src xs 3 ((xs.length:ℤ)+2+xs.length) 0 j true
def final_ (src:Cell) (xs:List Bool):=state src xs 4 ((xs.length:ℤ)+2+xs.length) 0 0 true

theorem start_ (src:Cell):Path (boot src) (header src 0) 1:=by
  let e:PairMedia.Edit:=⟨1,.right,.stay,.stay,none⟩
  have h:test src [] 0 0 0 0 false=some e:=rfl
  simpa [Path,boot,header,run,e,PairMedia.extend,Move.int,Move.code,displacement] using tick_ src [] 0 0 0 0 false e h (by simp) (by simp [e])

theorem scan (src:Cell) (n:ℕ) (ones:∀i<n,src (1+(i:ℤ)) 0=true) (zero:src (1+(n:ℤ)) 0=false):
    Path (header src 0) (state src [] 2 ((n:ℤ)+2) n 0 true) (n+1):=by
  have loop (j:ℕ) (small:j≤n):Path (header src 0) (header src j) j:=by
    induction j with
    | zero=>rfl
    | succ j ih=>
      let e:PairMedia.Edit:=⟨1,.right,.right,.stay,none⟩
      have hit:test src [] 1 (1+(j:ℤ)) j 0 true=some e:=by simp +decide [test,route_,e,ones j (by omega)]
      have step_:Path (header src j) (header src (j+1)) 1:=by
        simpa [Path,header,run,e,PairMedia.extend,Move.int,Move.code,displacement,add_assoc] using
          tick_ src [] 1 (1+(j:ℤ)) j 0 true e hit (by intro bad; exact ((by decide : (1:Fin 6)≠0) bad).elim) (by simp [e])
      exact then_ (ih (by omega)) step_
  let e:PairMedia.Edit:=⟨2,.right,.stay,.stay,none⟩
  have tag:test src [] 1 (1+(n:ℤ)) n 0 true=some e:=by simp +decide [test,route_,e,zero]
  have done_:Path (header src n) (state src [] 2 ((n:ℤ)+2) n 0 true) 1:=by
    have eq:1+(n:ℤ)+1=n+2:=by omega
    simpa [Path,header,run,e,PairMedia.extend,Move.int,Move.code,displacement,eq] using
      tick_ src [] 1 (1+(n:ℤ)) n 0 true e tag (by intro bad; exact ((by decide : (1:Fin 6)≠0) bad).elim) (by simp [e])
  exact then_ (loop n le_rfl) done_

theorem copied (src:Cell) (xs:List Bool) (data_:∀i:Fin xs.length,src ((xs.length:ℤ)+2+i.val) 0=xs.get i):
    Path (copy src xs 0) (copy src xs xs.length) xs.length:=by
  have loop (j:ℕ) (small:j≤xs.length):Path (copy src xs 0) (copy src xs j) j:=by
    induction j with
    | zero=>rfl
    | succ j ih=>
      have valid:j<xs.length:=by omega
      let i:Fin xs.length:=⟨j,valid⟩;let bit:=xs.get i;let ptr:=(xs.length:ℤ)+2+j;let cnt:ℤ:=(xs.length-j:ℕ)
      let e:PairMedia.Edit:=⟨2,.right,.left,.right,some bit⟩
      have get:src ptr 0=bit:=data_ i;have pos:cnt≠0:=by dsimp [cnt];omega
      have hit:test src (xs.take j) 2 ptr cnt j true=some e:=by simp +decide [test,route_,mark,e,pos,get]
      have num:cnt+(-1)=((xs.length-(j+1):ℕ):ℤ):=by dsimp [cnt];omega
      have appended:(xs.take j++[bit])=xs.take (j+1):=(List.take_succ_eq_append_getElem valid).symm
      have loc:(j:ℤ)=((xs.take j).length:ℤ):=by rw [List.length_take,Nat.min_eq_left valid.le]
      have act:=tick_ src (xs.take j) 2 ptr cnt j true e hit (by intro bad; exact ((by decide : (2:Fin 6)≠0) bad).elim) (by intro _ _;exact loc)
      have step_:Path (copy src xs j) (copy src xs (j+1)) 1:=by
        change WordSimulation.MultiTape.step device (state src (xs.take j) 2 ptr cnt j true)=_
        rw [act];simp [copy,e,PairMedia.extend,Move.int,Move.code,displacement,num,appended,ptr,add_assoc]
      exact then_ (ih valid.le) step_
  exact loop xs.length le_rfl

theorem return_home (src:Cell) (xs:List Bool):
    Path (copy src xs xs.length) (final_ src xs) (xs.length+2):=by
  let ptr:=(xs.length:ℤ)+2+xs.length
  let turn:PairMedia.Edit:=⟨3,.stay,.stay,.left,none⟩
  have begin_:test src xs 2 ptr 0 xs.length true=some turn:=by rfl
  have back:Path (copy src xs xs.length) (returning src xs ((xs.length:ℤ)-1)) 1:=by
    simpa [Path,copy,returning,ptr,run,turn,PairMedia.extend,Move.int,Move.code,displacement,sub_eq_add_neg] using
      tick_ src xs 2 ptr 0 xs.length true turn begin_ (by decide) (by simp [turn])
  have retreat (j:ℕ) (small:j≤xs.length):Path (returning src xs ((j:ℤ)-1)) (returning src xs (-1)) j:=by
    induction j with
    | zero=>rfl
    | succ j ih=>
      let e:PairMedia.Edit:=⟨3,.stay,.stay,.left,none⟩
      have live:outTape xs.reverse (j:ℤ) 1=true:=present xs.reverse ⟨j,by simp;omega⟩
      have tag:test src xs 3 ptr 0 j true=some e:=by simp +decide [test,route_,e,live]
      have step_:Path (returning src xs j) (returning src xs ((j:ℤ)-1)) 1:=by
        simpa [Path,returning,ptr,run,e,PairMedia.extend,Move.int,Move.code,displacement,sub_eq_add_neg] using
          tick_ src xs 3 ptr 0 j true e tag (by decide) (by simp [e])
      simpa [Nat.add_comm 1 j] using then_ step_ (ih (by omega))
  let e:PairMedia.Edit:=⟨4,.stay,.stay,.right,none⟩
  have left_:test src xs 3 ptr 0 (-1) true=some e:=by simp +decide [test,route_,e,left_blank xs.reverse (-1) (by decide)]
  have last:Path (returning src xs (-1)) (final_ src xs) 1:=by
    simpa [Path,returning,final_,ptr,run,e,PairMedia.extend,Move.int,Move.code,displacement] using
      tick_ src xs 3 ptr 0 (-1) true e left_ (by decide) (by simp [e])
  have all_:=then_ (then_ back (retreat xs.length le_rfl)) last
  simpa only [show 1+xs.length+1=xs.length+2 by omega] using all_

theorem extracted (src:Cell) (xs:List Bool) (bytes:view (fun z=>src z 0) 1 (xs.length+1+xs.length)=Exported.word xs):
    run device (boot src) (3*xs.length+4)=final_ src xs ∧
    device.table[WordSimulation.MultiTape.code (read (final_ src xs))]=none ∧
    (final_ src xs).head 2=0 ∧ (∀z h,(final_ src xs).tape 2 z h=Relativized.RawWriter.sourceCell (Fields.word xs) z h):=by
  let m:=fun z:ℤ=>src z 0;let L:=xs.length
  have form:(Fields.unary L).length=L+1:=by simp [Fields.unary]
  have both:view m 1 (Fields.unary L++xs).length=Fields.unary L++xs:=by rw [List.length_append,form];exact bytes
  obtain ⟨key,payload⟩:=view_split m 1 (Fields.unary L) xs both
  rw [form] at key payload
  obtain ⟨ones,zero⟩:=(ResidueHeaders.spec m 1 L).mp key
  have prefix_:=scan src L (fun i hi=>by simpa only [m,Nat.cast_add,Nat.cast_one] using ones i hi)
    (by simpa only [m,Nat.cast_add,Nat.cast_one] using zero)
  have bits:∀i:Fin xs.length,src ((xs.length:ℤ)+2+i.val) 0=xs.get i:=by
    have seen:=view_field m (1+(L+1)) L (fun i:Fin xs.length=>xs.get i) (by rw [List.ofFn_get];exact payload)
    intro i;convert seen i using 2;push_cast;dsimp [L,m];omega
  have part:=then_ (start_ src) prefix_
  have exact_:state src [] 2 ((L:ℤ)+2) L 0 true=copy src xs 0:=by simp [copy,L]
  rw [exact_] at part
  have end_:=then_ (then_ part (copied src xs bits)) (return_home src xs)
  have time_:3*xs.length+4=1+(L+1)+xs.length+(xs.length+2):=by dsimp [L];omega
  refine ⟨by rw [time_];exact end_,?_,rfl,fun z h=>output_cells xs z h⟩
  change device.table[WordSimulation.MultiTape.code (read (state src xs 4 _ _ _ true))]=none
  rw [decoded];rfl

end Paper7.CircuitBlocks.Boundary.EntryExtract
#print axioms Paper7.CircuitBlocks.Boundary.EntryExtract.extracted

