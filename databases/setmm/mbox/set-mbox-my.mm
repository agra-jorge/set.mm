$[ set-main.mm $]
$(
#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#
  Mathbox for Mingli Yuan
#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#
$)

  ${
    wrdf1d.w $e |- ( ph -> W e. Word D ) $.
    wrdf1d.f $e |- ( ph -> Fun `' W ) $.
    $( A one-to-one word maps its domain into its alphabet.  (Contributed by
       Mingli Yuan, 11-Aug-2026.) $)
    wrdf1d $p |- ( ph -> W : dom W -1-1-> D ) $=
      ( cdm wf1 wf ccnv wfun cc0 chash cfv cfzo co cword wcel wceq wrddm syl wa
      eqcomd wrdf feq2dd wb df-f1 a1i mpbir2and ) ACFZBCGZUIBCHZCIJZAKCLMNOZUIB
      CAUIUMACBPQZUIUMRDBCSTUBAUNUMBCHDBCUCTUDEUJUKULUAUEAUIBCUFUGUH $.
  $}

$(
-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-
  Longest simple paths
-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-

  We use the representation of simple paths by words from ~ df-wspthsn .
  By ~ wspthnle , the number of vertices bounds the length of a simple path.
  For a finite nonempty vertex set, the set of attainable lengths is therefore
  finite and contains zero.  We apply ~ fimaxre to this set and choose a path
  of maximum length in ~ wspthmaxw .

$)

  $( The length of a simple path represented by a word is a nonnegative
     integer.  (Contributed by Mingli Yuan, 11-Aug-2026.) $)
  wspthnn0 $p |- ( W e. ( N WSPathsN G ) -> N e. NN0 ) $=
    ( cwwspthsn co wcel cwwlksn cn0 wspthsswwlkn sseli cfv cword chash c1 caddc
    cvtx wceq wwlknbp1 simp1d syl ) CBADEZFCBAGEZFZBHFZUAUBCABIJUCUDCAPKLFCMKBN
    OEQABCRST $.

  $( If ` W ` represents a walk of length ` N ` and is the vertex sequence of a
     simple path, the edge sequence ` F ` has length ` N ` .  (Contributed by
     Mingli Yuan, 11-Aug-2026.) $)
  wspthnlen $p |- ( ( W e. ( N WWalksN G ) /\
                      F ( SPaths ` G ) W ) -> ( # ` F ) = N ) $=
    ( cwwlksn co wcel cspths cfv wbr wa chash c1 cmin caddc cwlks wceq 3syl syl
    simpr spthiswlk wlklenvm1 simpl cvtx cword wwlknbp1 simp3d oveq1d cc simp1d
    cn0 nn0cn pncan1 3eqtrd ) DCBEFGZADBHIJZKZALIZDLIZMNFZCMOFZMNFZCUQUPADBPIJU
    RUTQUOUPTDABUADABUBRUQUSVAMNUQUOUSVAQZUOUPUCZUOCUKGZDBUDIUEGZVCBCDUFZUGSUHU
    QCUIGZVBCQUQUOVEVHVDUOVEVFVCVGUJCULRCUMSUN $.

  ${
    wspthnle.v $e |- V = ( Vtx ` G ) $.
    $( Bound the length of a simple path by the number of vertices using the
       edge sequence and ~ pthhashvtx .  (Contributed by Mingli Yuan,
       11-Aug-2026.) $)
    wspthnleb $p |- ( ( W e. ( N WWalksN G ) /\
                        F ( SPaths ` G ) W ) -> N <_ ( # ` V ) ) $=
      ( cwwlksn co wcel cspths cfv wbr wa chash wspthnlen cpths simpr spthispth
      cle pthhashvtx 3syl eqbrtrrd ) ECBGHIZAEBJKLZMZANKZCDNKZSABCEOUEUDAEBPKLU
      FUGSLUCUDQEABREABDFTUAUB $.

    $d G f $.  $d N f $.  $d V f $.  $d W f $.
    $( The length of a simple path represented by a word is at most the number
       of vertices.  (Contributed by Mingli Yuan, 11-Aug-2026.) $)
    wspthnle $p |- ( W e. ( N WSPathsN G ) -> N <_ ( # ` V ) ) $=
      ( vf cwwspthsn co wcel cwwlksn cv cspths cfv wbr chash iswspthn wspthnleb
      wex wa cle ex exlimdv imp sylbi ) DBAGHIDBAJHIZFKZDALMNZFRZSBCOMTNZFABDPU
      EUHUIUEUGUIFUEUGUIUFABCDEQUAUBUCUD $.
  $}

  ${
    $d A f $.  $d A w $.  $d G f $.  $d G w $.
    wspth0.v $e |- V = ( Vtx ` G ) $.
    $( The singleton word for any vertex represents a simple path of length
       zero.  (Contributed by Mingli Yuan, 11-Aug-2026.)  (Revised by Mingli
       Yuan, 17-Dec-2026.) $)
    vtx0wspth $p |- ( A e. V -> <" A "> e. ( 0 WSPathsN G ) ) $=
      ( vf vw wcel cc0 co cv cfv wbr chash c1 wceq cword a1i c0 cfzo syl cspths
      cs1 cwwlksn wex cwwspthsn cvtx crab fveqeq2 eleqtrdi s1cld s1len wwlksn0s
      id elrabd eleqtrrdi wf s1cl wrdf fzo01 oveq2i fz0sn 3eqtr4ri feq2d mpbird
      cfz csn cvv wb 1vgrex 0spth 0ex breq1 spcev iswspthn sylanbrc ) ACGZAUBZH
      BUCIZGEJZVQBUAKZLZEUDZVQHBUEIGVPVQFJZMKNOZFBUFKZPZUGVRVPWDVQMKZNOZFVQWFWC
      VQNMUHVPAWEVPACWEVPUMDUIUJWHVPAUKZQUNFBULUOVPRVQVTLZWBVPWJHHVEIZCVQUPZVPW
      LHWGSIZCVQUPZVPVQCPGWNACUQCVQURTVPWKWMCVQWKWMOVPHNSIHVFWMWKUSWGNHSWIUTVAV
      BQVCVDVPBVGGWJWLVHBACDVIVQBCVGDVJTVDWAWJERVKVSRVQVTVLVMTEBHVQVNVO $.

    $d G a $.  $d V a $.
    $( A graph with a nonempty vertex set has a simple path of length zero.
       (Contributed by Mingli Yuan, 11-Aug-2026.)  (Revised by Mingli Yuan,
       17-Dec-2026.) $)
    wspth0ne0 $p |- ( V =/= (/) -> ( 0 WSPathsN G ) =/= (/) ) $=
      ( va c0 wne cv wcel wex cc0 cwwspthsn co cs1 vtx0wspth ne0d exlimiv sylbi
      n0 ) BEFDGZBHZDIJAKLZEFZDBRTUBDTUASMSABCNOPQ $.
  $}

  ${
    $d V n $.
    wspthlen.l $e |- L = { n e. ( 0 ... ( # ` V ) ) |
                           ( n WSPathsN G ) =/= (/) } $.
    $( The set of simple path lengths up to a given bound is finite.
       (Contributed by Mingli Yuan, 11-Aug-2026.) $)
    wspthlenfi $p |- L e. Fin $=
      ( cv cwwspthsn co c0 wne cc0 chash cfv cfz crab cfn wcel fzfi rabfi ax-mp
      eqeltri ) CAFBGHIJZAKDLMZNHZOZPEUDPQUEPQKUCRUBAUDSTUA $.

    $( The lengths in ` L ` are real numbers.  (Contributed by Mingli Yuan,
       11-Aug-2026.) $)
    wspthlenssre $p |- L C_ RR $=
      ( cn0 cr cc0 chash cfv cfz co cv cwwspthsn c0 wne ssrab3 fz0ssnn0 nn0ssre
      sstri ) CFGCHDIJZKLZFAMBNLOPAUBCEQUARTST $.

    ${
      $d G p $.  $d n p $.
      $( Each length in ` L ` is attained by a simple path.  (Contributed by
         Mingli Yuan, 11-Aug-2026.)  (Revised by Mingli Yuan, 17-Dec-2026.) $)
      wspthlenwex $p |- ( n e. L -> E. p p e. ( n WSPathsN G ) ) $=
        ( cv wcel cwwspthsn co c0 wne wex cc0 chash cfv cfz reqabi simprbi n0
        sylib ) AGZCHZUBBIJZKLZEGUDHEMUCUBNDOPQJZHUEUEACUFFRSEUDTUA $.
    $}

    $d G n $.
    wspthlen.v $e |- V = ( Vtx ` G ) $.
    $( If the vertex set is finite and nonempty, then ` L ` contains zero and
       hence is nonempty.  (Contributed by Mingli Yuan, 11-Aug-2026.)  (Revised
       by Mingli Yuan, 17-Dec-2026.) $)
    wspthlenne0 $p |- ( ( V e. Fin /\ V =/= (/) ) -> L =/= (/) ) $=
      ( cfn wcel c0 wne wa cc0 cv cwwspthsn co chash cfv cfz crab wceq cn0 3syl
      oveq1 neeq1d simpl hashcl 0elfz wspth0ne0 adantl elrabd eleqtrrdi ne0d )
      DGHZDIJZKZCLUOLAMZBNOZIJZALDPQZROZSCUOURLBNOZIJZALUTUPLTUQVAIUPLBNUCUDUOU
      MUSUAHLUTHUMUNUEDUFUSUGUBUNVBUMBDFUHUIUJEUKUL $.

    ${
      $d L m n $.
      $( A nonempty finite vertex set ensures that ` L ` has a greatest
         element.  (Contributed by Mingli Yuan, 11-Aug-2026.)  (Revised by
         Mingli Yuan, 17-Dec-2026.) $)
      wspthlenmax $p |- ( ( V e. Fin /\ V =/= (/) ) ->
                    E. n e. L A. m e. L m <_ n ) $=
        ( cr wss cfn wcel c0 wne wa cv cle wbr wral wrex wspthlenssre mp3an12i
        wspthlenfi wspthlenne0 fimaxre ) DHIDJKEJKELMNDLMAOBOPQADRBDSBCDEFTBCDE
        FUBBCDEFGUCBADUDUA $.
    $}

    ${
      $d N n $.
      $( If the vertex set is finite, then ` L ` contains the length of every
         simple path, by ~ wspthnle .  (Contributed by Mingli Yuan,
         11-Aug-2026.) $)
      wspthlenel $p |- ( ( V e. Fin /\ W e. ( N WSPathsN G ) ) -> N e. L ) $=
        ( cfn wcel cwwspthsn co wa cv c0 wne cc0 chash cn0 adantl cfv crab wceq
        cfz oveq1 neeq1d cle wspthnn0 hashcl adantr wspthnle elfz2nn0 syl3anbrc
        wbr simpr ne0d elrabd eleqtrrdi ) EIJZFDBKLZJZMZDANZBKLZOPZAQERUAZUDLZU
        BCVBVEUTOPADVGVCDUCVDUTOVCDBKUEUFVBDSJZVFSJZDVFUGUNZDVGJVAVHUSBDFUHTUSV
        IVAEUIUJVAVJUSBDEFHUKTDVFULUMVBUTFUSVAUOUPUQGUR $.
    $}

    ${
      $d L k $.  $d M k $.  $d M n $.  $d N k $.
      $( An upper bound for ` L ` bounds the length of any given simple path.
         (Contributed by Mingli Yuan, 11-Aug-2026.) $)
      wspthlenle $p |- ( ( V e. Fin /\ A. k e. L k <_ N /\
                            W e. ( M WSPathsN G ) ) -> M <_ N ) $=
        ( cfn wcel cv cle wbr wral cwwspthsn co w3a breq1 simp2 3adant2 rspcdva
        wspthlenel ) GKLZAMZFNOZADPZHECQRLZSUGEFNOADEUFEFNTUEUHUIUAUEUIEDLUHBCD
        EGHIJUDUBUC $.
    $}

    ${
      $d L k m $.  $d L k w $.  $d N k m $.  $d N k w $.  $d V m $.  $d V w $.
      $d m n $.
      $( An upper bound for ` L ` bounds the lengths of all simple paths.
         (Contributed by Mingli Yuan, 11-Aug-2026.) $)
      wspthlenallle $p |- ( ( V e. Fin /\ A. k e. L k <_ N ) ->
             A. m A. w ( w e. ( m WSPathsN G ) -> m <_ N ) ) $=
        ( cfn wcel cv cle wbr wral wa cwwspthsn co wi wspthlenle alrimivv
        3expia ) HKLZBMGNOBFPZQAMZCMZERSLZUGGNOZTCAUDUEUHUIBDEFUGGHUFIJUAUCUB
        $.
    $}

    ${
      $d L k m n $.  $d L k n w $.  $d V m $.  $d V w $.
      $( There is an attainable length that bounds the lengths of all simple
         paths.  (Contributed by Mingli Yuan, 11-Aug-2026.)  (Revised by Mingli
         Yuan, 17-Dec-2026.) $)
      wspthmax $p |- ( ( V e. Fin /\ V =/= (/) ) ->
             E. n e. L A. m A. w ( w e. ( m WSPathsN G ) -> m <_ n ) ) $=
        ( vk cfn wcel c0 wne wa cv cle wbr wral cwwspthsn wal co wi wspthlenmax
        wspthlenallle ad2ant2rl reximddv ) FJKZFLMZNIOCOZPQIERZAOBOZDSUAKUKUIPQ
        UBATBTZCEUGUJULUHUIEKAIBCDEUIFGHUDUEICDEFGHUCUF $.
    $}
  $}

  ${
    $d G k m n p $.  $d G k n p w $.  $d V k m n p $.  $d V k n p w $.
    wspthmaxw.v $e |- V = ( Vtx ` G ) $.
    $( A graph with a finite nonempty vertex set has a longest simple path.
       Choose a word ` p ` attaining the maximum length from ~ wspthmax and use
       ~ ssrexv to quantify the length over ` NN0 ` .  (Contributed by Mingli
       Yuan, 11-Aug-2026.)  (Revised by Mingli Yuan, 18-Dec-2026.) $)
    wspthmaxw $p |- ( ( V e. Fin /\ V =/= (/) ) ->
           E. n e. NN0 E. p ( p e. ( n WSPathsN G ) /\
             A. m A. w ( w e. ( m WSPathsN G ) -> m <_ n ) ) ) $=
      ( vk cv cwwspthsn co c0 wne cc0 cn0 wcel wa wal wex wrex cfv cfz crab wss
      chash cfn cle wbr wi ssrab2 fz0ssnn0 sstri weq neeq1d cbvrabv wspthlenwex
      oveq1 ad2antrl simprr alrimiv 19.29r syl2anc wspthmax reximddv ssrexv
      mpsyl ) HIZDJKZLMZHNEUEUAZUBKZUCZOUDEUFPELMQZFICIZDJKZPZAIBIZDJKPVQVNUGUH
      UIARBRZQFSZCVLTVSCOTVLVKOVIHVKUJVJUKULVMVRVSCVLVMVNVLPZVRQQZVPFSZVRFRVSVT
      WBVMVRCDVLEFVIVOLMHCVKHCUMVHVOLVGVNDJUQUNUOZUPURWAVRFVMVTVRUSUTVPVRFVAVBA
      BCDVLEWCGVCVDVSCVLOVEVF $.
  $}

$(
-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-
  Extending simple paths
-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-

  In an undirected pseudograph, a simple path can be extended by one edge to
  any vertex adjacent to its last vertex that has not yet occurred on the path.
  Thus every neighbor of the last vertex of a longest simple path is already on
  the path.

$)

  $( The vertices of a simple path are distinct, so the converse of the vertex
     word ` P ` is a function.  As in ~ upgrwlkdvspth , dv stands for distinct
     vertices.  (Contributed by Mingli Yuan, 11-Aug-2026.) $)
  spthdv $p |- ( F ( SPaths ` G ) P -> Fun `' P ) $=
    ( cspths cfv wbr ctrls ccnv wfun isspth simprbi ) BACDEFBACGEFAHIABCJK $.

  ${
    $d G f $.  $d P f $.
    $( In an undirected pseudograph, a walk given by a word of distinct
       vertices admits a sequence of edge indices making it a simple path.
       This is the word version of ~ upgrwlkdvspth .  (Contributed by Mingli
       Yuan, 11-Aug-2026.)  (Revised by Mingli Yuan, 20-Dec-2026.) $)
    upgrwwlkdvspth $p |- ( ( G e. UPGraph /\ P e. ( WWalks ` G ) /\
                              Fun `' P ) ->
                            E. f f ( SPaths ` G ) P ) $=
      ( cupgr wcel cwwlks cfv ccnv wfun w3a cv cwlks wbr cspths wlkiswwlksupgr2
      wex imp 3adant3 wa adantr simp1 simpr upgrwlkdvspth syl3anc ex eximdv mpd
      simp3 ) CDEZACFGEZAHIZJZBKZACLGMZBPZUMACNGMZBPUIUJUOUKUIUJUOABCOQRULUNUPB
      ULUNUPULUNSUIUNUKUPULUIUNUIUJUKUATULUNUBULUKUNUIUJUKUHTAUMCUCUDUEUFUG $.
  $}

  ${
    $d G f $.  $d N f $.  $d W f $.
    $( The vertices of a simple path of length ` N ` are distinct.  Apply
       ~ spthdv to an edge sequence supplied by ~ wspthnp .  (Contributed by
       Mingli Yuan, 11-Aug-2026.)  (Revised by Mingli Yuan, 20-Dec-2026.) $)
    wspthndv $p |- ( W e. ( N WSPathsN G ) -> Fun `' W ) $=
      ( vf cwwspthsn co wcel cv cspths cfv wbr wex ccnv wfun cn0 cvv wa cwwlksn
      wspthnp simp3d spthdv exlimiv syl ) CBAEFGZDHZCAIJKZDLZCMNZUDBOGAPGQCBARF
      GUGDABCSTUFUHDCUEAUAUBUC $.
  $}

  $( The vertex word of a simple path of length ` N ` is a word over the vertex
     set of the graph.  (Contributed by Mingli Yuan, 11-Aug-2026.) $)
  wspthnwrd $p |- ( W e. ( N WSPathsN G ) ->
                         W e. Word ( Vtx ` G ) ) $=
    ( cwwspthsn co wcel cwwlksn cfv cword wspthsswwlkn sseli cn0 chash c1 caddc
    cvtx wceq wwlknbp1 simp2d syl ) CBADEZFCBAGEZFZCAPHIFZUAUBCABJKUCBLFUDCMHBN
    OEQABCRST $.

  $( The vertex word of a simple path of length ` N ` maps its domain
     one-to-one into the vertex set.  Combine ~ wspthnwrd and ~ wspthndv using
     ~ df-f1 .  (Contributed by Mingli Yuan, 11-Aug-2026.) $)
  wspthnf1vtx $p |- ( W e. ( N WSPathsN G ) ->
      W : dom W -1-1-> ( Vtx ` G ) ) $=
    ( cwwspthsn co wcel cdm cvtx cfv wf1 wf ccnv wfun cc0 chash cfzo cword wceq
    wspthnwrd syl wrddm eqcomd wrdf feq2dd wspthndv wa wb df-f1 a1i mpbir2and )
    CBADEFZCGZAHIZCJZULUMCKZCLMZUKNCOIPEZULUMCUKCUMQFZUQULRABCSZURULUQUMCUAUBTU
    KURUQUMCKUSUMCUCTUDABCUEUNUOUPUFUGUKULUMCUHUIUJ $.

  $( Appending a vertex ` S ` outside the range of ` W ` preserves injectivity
     of the vertex word.  No adjacency assumption is needed.  (Contributed by
     Mingli Yuan, 11-Aug-2026.)  (Revised by Mingli Yuan, 20-Dec-2026.) $)
  wspthnextf1 $p |- ( ( W e. ( N WSPathsN G ) /\
                         S e. ( Vtx ` G ) /\ -. S e. ran W ) ->
      ( W ++ <" S "> ) : dom ( W ++ <" S "> ) -1-1-> ( Vtx ` G ) ) $=
    ( cwwspthsn co wcel cvtx cfv crn w3a cs1 3ad2ant1 3ad2ant2 cdm wf1 cin wceq
    wn c0 cvv fvexd cword wspthnwrd s1cl wspthnf1vtx s1f1 csn s1rn ineq2d simp3
    id disjsn sylibr eqtrd ccatf1 ) DCBEFGZABHIZGZADJZGSZKZDALZURUAVBBHUBUQUSDU
    RUCZGVABCDUDMUSUQVCVDGVAAURUENUQUSDOURDPVABCDUFMUSUQVCOURVCPVAUSURAUSULUGNV
    BUTVCJZQUTAUHZQZTVBVEVFUTUSUQVEVFRVAAURUINUJVBVAVGTRUQUSVAUKUTAUMUNUOUP $.

  $( After appending a vertex outside the range of ` W ` , the converse of the
     extended word is a function.  This expresses the distinctness of its
     vertices.  (Contributed by Mingli Yuan, 11-Aug-2026.) $)
  wspthnextdv $p |- ( ( W e. ( N WSPathsN G ) /\
                          S e. ( Vtx ` G ) /\ -. S e. ran W ) ->
                         Fun `' ( W ++ <" S "> ) ) $=
    ( cwwspthsn wcel cvtx cfv crn w3a cs1 cconcat cdm wf1 ccnv wfun wspthnextf1
    co wn wf df-f1 simprbi syl ) DCBERFABGHZFADIFSJDAKLRZMZUDUENZUEOPZABCDQUGUF
    UDUETUHUFUDUEUAUBUC $.

  $( Appending a vertex adjacent to the last vertex of a simple path of length
     ` N ` gives a walk of length ` N + 1 ` .  The appended vertex may already
     occur on the path.  (Contributed by Mingli Yuan, 11-Aug-2026.)  (Revised
     by Mingli Yuan, 20-Dec-2026.) $)
  wspthnextwwlk $p |- ( ( W e. ( N WSPathsN G ) /\
                           S e. ( Vtx ` G ) /\
                           { ( lastS ` W ) , S } e. ( Edg ` G ) ) ->
      ( W ++ <" S "> ) e. ( ( N + 1 ) WWalksN G ) ) $=
    ( cwwspthsn co wcel cwwlksn cvtx cfv clsw cpr cedg cs1 cconcat wspthsswwlkn
    c1 caddc sseli eqid wwlksnext syl3an1 ) DCBEFZGDCBHFZGABIJZGDKJALBMJZGDANOF
    CQRFBHFGUCUDDBCPSADUFBCUEUETUFTUAUB $.

  $( Lemma for ~ wspthnext .  Adjacency gives a walk one edge longer by
     ~ wspthnextwwlk .  The condition that ` S ` is new gives distinct vertices
     by ~ wspthnextdv .  (Contributed by Mingli Yuan, 11-Aug-2026.)  (Revised
     by Mingli Yuan, 20-Dec-2026.) $)
  wspthnextlem $p |- ( ( W e. ( N WSPathsN G ) /\
                         S e. ( Vtx ` G ) /\
                         ( { ( lastS ` W ) , S } e. ( Edg ` G ) /\
                           -. S e. ran W ) ) ->
      ( ( W ++ <" S "> ) e. ( ( N + 1 ) WWalksN G ) /\
        Fun `' ( W ++ <" S "> ) ) ) $=
    ( cwwspthsn co wcel cvtx cfv clsw cpr crn wn wa w3a cs1 cconcat c1 syld3an3
    cedg caddc cwwlksn ccnv wfun simp3 simpld wspthnextwwlk simprd wspthnextdv
    jca ) DCBEFGZABHIGZDJIAKBTIGZADLGMZNZOZDAPQFZCRUAFBUBFGZUQUCUDZUKULUOUMURUP
    UMUNUKULUOUEZUFABCDUGSUKULUOUNUSUPUMUNUTUHABCDUISUJ $.

  ${
    $d G f $.  $d S f $.  $d W f $.
    $( In an undirected pseudograph, appending a vertex adjacent to the last
       vertex of a simple path extends the path by one edge if the vertex does
       not already occur on the path.  Use ~ upgrwwlkdvspth to obtain the edge
       indices of the extended path.  (Contributed by Mingli Yuan,
       11-Aug-2026.) $)
    wspthnext $p |- ( ( G e. UPGraph /\
        ( W e. ( N WSPathsN G ) /\ S e. ( Vtx ` G ) /\
          ( { ( lastS ` W ) , S } e. ( Edg ` G ) /\ -. S e. ran W ) ) ) ->
        ( W ++ <" S "> ) e. ( ( N + 1 ) WSPathsN G ) ) $=
      ( vf cupgr wcel cwwspthsn co cvtx cfv clsw cpr cedg crn wn wa w3a cs1 syl
      cconcat c1 caddc cwwlksn cv cspths wbr wex ccnv simpr wspthnextlem simpld
      wfun cwwlks simpl wwlkswwlksn simprd 3jca upgrwwlkdvspth iswspthn sylibr
      jca ) BFGZDCBHIGABJKGDLKAMBNKGADOGPQRZQZDASUAIZCUBUCIZBUDIGZEUEVFBUFKUGEU
      HZQVFVGBHIGVEVHVIVEVHVFUIUMZVEVDVHVJQVCVDUJABCDUKTZULZVEVCVFBUNKGZVJRVIVE
      VCVMVJVCVDUOVEVHVMVLBVGVFUPTVEVHVJVKUQURVFEBUSTVBEBVGVFUTVA $.
  $}

  ${
    $d G m w $.  $d N m w $.  $d S m w $.  $d W m w $.  $d m w $.
    $( In an undirected pseudograph, every vertex joined by an edge to the last
       vertex of a longest simple path occurs on the path.  If ` S ` did not
       occur in ` W ` , ~ wspthnext would give a simple path of length
       ` ( N + 1 ) ` , contradicting the upper bound ` N ` .

       Here ` N ` counts the edges of the path represented by ` W ` .  If
       ` N = 0 ` , the path consists of a single vertex.  The conclusion then
       says that ` S ` is that vertex, so the edge in the antecedent is a loop
       in ` G ` .  (Contributed by Mingli Yuan, 11-Aug-2026.)  (Revised by
       Mingli Yuan, 20-Dec-2026.)  (Revised by Mingli Yuan, 22-Dec-2026.) $)
    wspthmaxend $p |- ( ( ( G e. UPGraph /\
          W e. ( N WSPathsN G ) /\
          A. m A. w ( w e. ( m WSPathsN G ) -> m <_ N ) ) /\
        ( S e. ( Vtx ` G ) /\
          { ( lastS ` W ) , S } e. ( Edg ` G ) ) ) ->
        S e. ran W ) $=
      ( wcel cwwspthsn co cv cle wbr wi wal cfv wa c1 caddc wn cvv w3a cvtx cpr
      cupgr clsw cedg crn clt cn0 simpl2 wspthnn0 nn0re 3syl ltp1d peano2re syl
      cr ltnled mpbid cs1 cconcat simpll3 simpll1 simpll2 simplrl simplrr simpr
      jca wspthnext syl13anc ovex wceq simpl oveq1d eleq12d breq1d spc2gv mp2an
      imbi12d sylc ex mt3d ) DUDGZFEDHIGZAJZCJZDHIZGZWFEKLZMZANCNZUAZBDUBOGZFUE
      OBUCDUFOGZPZPZBFUGGZEQRIZEKLZWPEWRUHLWSSWPEWPWDEUIGEUQGZWCWDWKWOUJDEFUKEU
      LUMZUNWPEWRXAWPWTWRUQGXAEUOUPURUSWPWQSZWSWPXBPZWKFBUTZVAIZWRDHIZGZWSWCWDW
      KWOXBVBXCWCWDWMWNXBPXGWCWDWKWOXBVCWCWDWKWOXBVDWLWMWNXBVEXCWNXBWLWMWNXBVFW
      PXBVGVHBDEFVIVJWRTGXETGWKXGWSMZMEQRVKFXDVAVKWJXHCAWRXETTWFWRVLZWEXEVLZPZW
      HXGWIWSXKWEXEWGXFXIXJVGXKWFWRDHXIXJVMZVNVOXKWFWREKXLVPVSVQVRVTWAWB $.
  $}

$(
-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-
  Trees and spanning trees
-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-

  The standard graph-theoretic background for this section can be found in
  section 1.5 of [Diestel].

$)

  $c Tree SpanningTree $.

  $( Extend class notation with the class of trees. $)
  ctree $a class Tree $.

  $( Extend class notation with the spanning-tree relation. $)
  csptr $a class SpanningTree $.

  ${
    $( Define a tree as a nonempty connected acyclic undirected pseudograph.
       The nonemptiness condition is necessary because the empty graph is a
       connected graph by ~ 0conngr .  Since an acyclic undirected pseudograph
       is simple by ~ upgracycusgr , this is equivalent to the standard
       simple-graph formulation, Definition in [Diestel] p. 14.  (Contributed
       by Mingli Yuan, 11-Aug-2026.) $)
    df-tree $a |- Tree = { g | ( ( g e. UPGraph /\ g e. ConnGraph /\
                  g e. AcyclicGraph ) /\ ( Vtx ` g ) =/= (/) ) } $.
  $}

  ${
    $d g t $.
    $( Define the relation which holds when the first argument is a spanning
       tree of the second argument.  The use of ` SubGraph ` preserves indexed
       edge identities, and equality of the vertex sets makes the subgraph
       spanning.  See ~ issubgr for the main characterization of ` SubGraph ` .
       For the standard formulation, see Definition in [Diestel] p. 14.
       (Contributed by Mingli Yuan, 11-Aug-2026.) $)
    df-sptr $a |- SpanningTree = { <. t , g >. |
                ( ( t e. Tree /\ t SubGraph g ) /\
                  ( Vtx ` t ) = ( Vtx ` g ) ) } $.
  $}

  ${
    $d g G $.
    $( Characterization of a tree.  Both sides imply that ` G ` is a set.
       (Contributed by Mingli Yuan, 11-Aug-2026.)  (Revised by Mingli Yuan,
       16-Dec-2026.) $)
    istree $p |- ( G e. Tree <->
        ( ( G e. UPGraph /\ G e. ConnGraph /\ G e. AcyclicGraph ) /\
          ( Vtx ` G ) =/= (/) ) ) $=
      ( vg ctree wcel cvv cupgr cconngr cacycgr w3a cvtx cfv c0 wne elex simpl1
      wa elexd cv wceq eleq1 3anbi123d neeq1d anbi12d df-tree elab2g pm5.21nii
      fveq2 ) ACDAEDAFDZAGDZAHDZIZAJKZLMZPZACNUNAFUHUIUJUMOQBRZFDZUOGDZUOHDZIZU
      OJKZLMZPUNBACEUOASZUSUKVAUMVBUPUHUQUIURUJUOAFTUOAGTUOAHTUAVBUTULLUOAJUGUB
      UCBUDUEUF $.
  $}

  ${
    istreed.g $e |- ( ph -> G e. UPGraph ) $.
    istreed.c $e |- ( ph -> G e. ConnGraph ) $.
    istreed.a $e |- ( ph -> G e. AcyclicGraph ) $.
    istreed.v $e |- ( ph -> ( Vtx ` G ) =/= (/) ) $.
    $( Deduce that a graph is a tree from its defining properties.
       (Contributed by Mingli Yuan, 16-Dec-2026.) $)
    istreed $p |- ( ph -> G e. Tree ) $=
      ( cupgr wcel cconngr cacycgr w3a cvtx cfv c0 wne wa ctree 3jca jca istree
      sylibr ) ABGHZBIHZBJHZKZBLMNOZPBQHAUEUFAUBUCUDCDERFSBTUA $.
  $}

  ${
    treed.1 $e |- ( ph -> G e. Tree ) $.
    $( A tree is an undirected pseudograph.  (Contributed by Mingli Yuan,
       11-Aug-2026.)  (Revised by Mingli Yuan, 16-Dec-2026.) $)
    treeupgrd $p |- ( ph -> G e. UPGraph ) $=
      ( cupgr wcel cconngr cacycgr w3a cvtx cfv c0 ctree wa istree sylib simpld
      wne simp1d ) ABDEZBFEZBGEZASTUAHZBIJKQZABLEUBUCMCBNOPR $.

    $( A tree is connected.  (Contributed by Mingli Yuan, 11-Aug-2026.)
       (Revised by Mingli Yuan, 16-Dec-2026.) $)
    treeconngrd $p |- ( ph -> G e. ConnGraph ) $=
      ( cupgr wcel cconngr cacycgr w3a cvtx cfv c0 ctree wa istree sylib simpld
      wne simp2d ) ABDEZBFEZBGEZASTUAHZBIJKQZABLEUBUCMCBNOPR $.

    $( A tree is acyclic.  (Contributed by Mingli Yuan, 11-Aug-2026.)  (Revised
       by Mingli Yuan, 16-Dec-2026.) $)
    treeacycgrd $p |- ( ph -> G e. AcyclicGraph ) $=
      ( cupgr wcel cconngr cacycgr w3a cvtx cfv c0 ctree wa istree sylib simpld
      wne simp3d ) ABDEZBFEZBGEZASTUAHZBIJKQZABLEUBUCMCBNOPR $.

    $( A tree has a nonempty vertex set.  (Contributed by Mingli Yuan,
       11-Aug-2026.)  (Revised by Mingli Yuan, 16-Dec-2026.) $)
    treevtxne0d $p |- ( ph -> ( Vtx ` G ) =/= (/) ) $=
      ( cupgr wcel cconngr cacycgr w3a cvtx cfv c0 ctree wa istree sylib simprd
      wne ) ABDEBFEBGEHZBIJKQZABLERSMCBNOP $.

    $( A tree is a simple graph.  (Contributed by Mingli Yuan, 11-Aug-2026.)
       (Revised by Mingli Yuan, 16-Dec-2026.) $)
    treeusgrd $p |- ( ph -> G e. USGraph ) $=
      ( cupgr wcel cacycgr cusgr treeupgrd treeacycgrd upgracycusgr syl2anc ) A
      BDEBFEBGEABCHABCIBJK $.
  $}

  ${
    sngrtreed.u $e |- ( ph -> U e. V ) $.
    $( The edgeless graph on one vertex is a tree.  (Contributed by Mingli
       Yuan, 13-Aug-2026.)  (Revised by Mingli Yuan, 16-Dec-2026.) $)
    sngrtreed $p |- ( ph -> <. { U } , (/) >. e. Tree ) $=
      ( csn cop cvv wcel cupgr snex a1i upgr0eop syl cvtx cfv wceq cconngr opex
      c0 syl2anc opvtxfvi 1conngr cumgr chash c1 cacycgr usgr0eop usgrumgr 3syl
      0ex cusgr hashsng eqcomi acycgr1v wne snnzg eqnetrrd istreed ) ABEZSFZAUS
      GHZUTIHVAABJZKZUSGLMAUTGHZUTNOZUSPZUTQHVDAUSSRKVFASUSVBUJUAZKUTBGUBTAUTUC
      HZUSUDOUEPZUTUFHAVAUTUKHVHVCUSGUGUTUHUIABCHZVIDBCULMUTUSVEUSVGUMZUNTAUSVE
      SUSVEPAVKKAVJUSSUODBCUPMUQUR $.
  $}

  ${
    sngrsubgrd.g $e |- ( ph -> G e. V ) $.
    sngrsubgrd.u $e |- ( ph -> U e. ( Vtx ` G ) ) $.
    $( The edgeless graph on a vertex of a graph is a subgraph of that graph.
       (Contributed by Mingli Yuan, 13-Aug-2026.)  (Revised by Mingli Yuan,
       16-Dec-2026.) $)
    sngrsubgrd $p |- ( ph -> <. { U } , (/) >. SubGraph G ) $=
      ( wcel csn c0 cop cvv wa cvtx cfv wfun wceq a1i jca 0ex crn wss ciedg wbr
      cedg csubgr opex snex opvtxfvi snssd eqsstrd fun0 opiedgfvi funeqd mpbird
      edgval rneqi rn0 3eqtri egrsubgr syl3anc ) ACDGZBHZIJZKGZLVCMNZCMNZUAVCUB
      NZOZVCUDNZIPZLVCCUEUCAVAVDEVDAVBIUFQRAVEVBVFVEVBPAIVBBUGZSUHQABVFFUIUJAVH
      VJAVHIOZVLAUKQAVGIVGIPAIVBVKSULZQUMUNVJAVIVGTITIVCUOVGIVMUPUQURQRVCKCDUSU
      T $.
  $}

  ${
    $d g t $.
    $( The spanning-tree relation is a relation.  (Contributed by Mingli Yuan,
       11-Aug-2026.) $)
    relsptr $p |- Rel SpanningTree $=
      ( vt vg cv ctree wcel csubgr wbr wa cvtx cfv wceq csptr df-sptr relopabi
      ) ACZDEOBCZFGHOIJPIJKHABLABMN $.
  $}

  ${
    $d g t $.  $d g G $.  $d g T $.  $d t G $.  $d t T $.
    $( Characterization of a spanning tree.  On the left, ~ relsptr and
       ~ brrelex12i imply that both graphs are sets.  On the right this follows
       from ~ subgrv .  (Contributed by Mingli Yuan, 11-Aug-2026.)  (Revised by
       Mingli Yuan, 16-Dec-2026.) $)
    issptr $p |- ( T SpanningTree G <->
        ( ( T e. Tree /\ T SubGraph G ) /\
          ( Vtx ` T ) = ( Vtx ` G ) ) ) $=
      ( vt vg csptr wbr cvv wcel wa ctree csubgr cvtx relsptr brrelex12i simplr
      cfv wceq cv anbi12d fveq2d subgrv syl simpl simpr breq12d eqeq12d df-sptr
      eleq1d brabga pm5.21nii ) ABEFAGHBGHIZAJHZABKFZIZALPZBLPZQZIZABEMNURUMUKU
      LUMUQOABUAUBCRZJHZUSDRZKFZIZUSLPZVALPZQZIURCDABEGGUSAQZVABQZIZVCUNVFUQVIU
      TULVBUMVIUSAJVGVHUCZUHVIUSAVABKVJVGVHUDZUESVIVDUOVEUPVIUSALVJTVIVABLVKTUF
      SCDUGUIUJ $.
  $}

  ${
    issptrd.t $e |- ( ph -> T e. Tree ) $.
    issptrd.s $e |- ( ph -> T SubGraph G ) $.
    issptrd.v $e |- ( ph -> ( Vtx ` T ) = ( Vtx ` G ) ) $.
    $( Deduce that a tree spans a graph from the subgraph relation and equality
       of the vertex sets.  (Contributed by Mingli Yuan, 16-Dec-2026.) $)
    issptrd $p |- ( ph -> T SpanningTree G ) $=
      ( ctree wcel csubgr wbr wa cvtx cfv wceq csptr jca issptr sylibr ) ABGHZB
      CIJZKZBLMCLMNZKBCOJAUAUBASTDEPFPBCQR $.
  $}

  ${
    sptrd.1 $e |- ( ph -> T SpanningTree G ) $.
    $( A spanning tree is a tree.  (Contributed by Mingli Yuan, 11-Aug-2026.)
       (Revised by Mingli Yuan, 16-Dec-2026.) $)
    sptrtreed $p |- ( ph -> T e. Tree ) $=
      ( ctree wcel csubgr wbr cvtx cfv wceq csptr wa issptr sylib simplld ) ABE
      FZBCGHZBIJCIJKZABCLHQRMSMDBCNOP $.

    $( A spanning tree is a subgraph of the graph it spans.  (Contributed by
       Mingli Yuan, 11-Aug-2026.)  (Revised by Mingli Yuan, 16-Dec-2026.) $)
    sptrsubgrd $p |- ( ph -> T SubGraph G ) $=
      ( ctree wcel csubgr wbr cvtx cfv wceq csptr wa issptr sylib simplrd ) ABE
      FZBCGHZBIJCIJKZABCLHQRMSMDBCNOP $.

    $( A spanning tree has the same vertices as the graph it spans.
       (Contributed by Mingli Yuan, 11-Aug-2026.)  (Revised by Mingli Yuan,
       16-Dec-2026.) $)
    sptrvtxd $p |- ( ph -> ( Vtx ` T ) = ( Vtx ` G ) ) $=
      ( ctree wcel csubgr wbr wa cvtx cfv wceq csptr issptr sylib simprd ) ABEF
      BCGHIZBJKCJKLZABCMHQRIDBCNOP $.
  $}

$( (End of Mingli Yuan's mathbox.) $)
