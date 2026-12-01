import Bzip2.Oracle.Compress

/-!
# Oracle byte-exact compression tests

Checks periodic streams against the vendored compressor's output (`tests/vectors/byte-exact`,
made by `generate.py` from the vendored `bzip2`).
Every stream is compared byte for byte. The blocks under and over 10 000 bytes
(`blocksort.c:1044-1046` picks `fallbackSort` below that size) are generated here and compared
with the vendored stream, at levels 1, 5 and 9: `ab` repeated 4999 and 5500 times, `a` repeated
9999 and 11000 times, and a 1000-byte pattern repeated 9 and 11 times. For those six cases,
the vendored streams at the three levels differ only in the header's level digit
(`compress.c:626-627`); the hex below is the level 9 stream and `golden` sets the digit.
The compiled byte-exact vector check also covers a level-1 block that
reaches `nblockMAX` with one input byte pending (`full-block-pending-run`), at levels 1, 5 and 9.
-/

open Bzip2.Oracle

#guard match compress 1 "a".toUTF8 with
  | .ok z => z == ByteArray.mk #[
  0x42, 0x5a, 0x68, 0x31, 0x31, 0x41, 0x59, 0x26, 0x53, 0x59, 0x19, 0x93,
  0x9b, 0x6b, 0x00, 0x00, 0x00, 0x01, 0x00, 0x20, 0x00, 0x20, 0x00, 0x21,
  0x18, 0x46, 0x82, 0xee, 0x48, 0xa7, 0x0a, 0x12, 0x03, 0x32, 0x73, 0x6d,
  0x60
 ]
  | .error _ => false

#guard match compress 5 "a".toUTF8 with
  | .ok z => z == ByteArray.mk #[
  0x42, 0x5a, 0x68, 0x35, 0x31, 0x41, 0x59, 0x26, 0x53, 0x59, 0x19, 0x93,
  0x9b, 0x6b, 0x00, 0x00, 0x00, 0x01, 0x00, 0x20, 0x00, 0x20, 0x00, 0x21,
  0x18, 0x46, 0x82, 0xee, 0x48, 0xa7, 0x0a, 0x12, 0x03, 0x32, 0x73, 0x6d,
  0x60
 ]
  | .error _ => false

#guard match compress 9 "a".toUTF8 with
  | .ok z => z == ByteArray.mk #[
  0x42, 0x5a, 0x68, 0x39, 0x31, 0x41, 0x59, 0x26, 0x53, 0x59, 0x19, 0x93,
  0x9b, 0x6b, 0x00, 0x00, 0x00, 0x01, 0x00, 0x20, 0x00, 0x20, 0x00, 0x21,
  0x18, 0x46, 0x82, 0xee, 0x48, 0xa7, 0x0a, 0x12, 0x03, 0x32, 0x73, 0x6d,
  0x60
 ]
  | .error _ => false

#guard match compress 1 "abab".toUTF8 with
  | .ok z => z == ByteArray.mk #[
  0x42, 0x5a, 0x68, 0x31, 0x31, 0x41, 0x59, 0x26, 0x53, 0x59, 0x87, 0x38,
  0xe0, 0xf6, 0x00, 0x00, 0x00, 0x81, 0x00, 0x30, 0x00, 0x20, 0x00, 0x21,
  0x00, 0x82, 0x23, 0x17, 0x72, 0x45, 0x38, 0x50, 0x90, 0x87, 0x38, 0xe0,
  0xf6
 ]
  | .error _ => false

#guard match compress 5 "abab".toUTF8 with
  | .ok z => z == ByteArray.mk #[
  0x42, 0x5a, 0x68, 0x35, 0x31, 0x41, 0x59, 0x26, 0x53, 0x59, 0x87, 0x38,
  0xe0, 0xf6, 0x00, 0x00, 0x00, 0x81, 0x00, 0x30, 0x00, 0x20, 0x00, 0x21,
  0x00, 0x82, 0x23, 0x17, 0x72, 0x45, 0x38, 0x50, 0x90, 0x87, 0x38, 0xe0,
  0xf6
 ]
  | .error _ => false

#guard match compress 9 "abab".toUTF8 with
  | .ok z => z == ByteArray.mk #[
  0x42, 0x5a, 0x68, 0x39, 0x31, 0x41, 0x59, 0x26, 0x53, 0x59, 0x87, 0x38,
  0xe0, 0xf6, 0x00, 0x00, 0x00, 0x81, 0x00, 0x30, 0x00, 0x20, 0x00, 0x21,
  0x00, 0x82, 0x23, 0x17, 0x72, 0x45, 0x38, 0x50, 0x90, 0x87, 0x38, 0xe0,
  0xf6
 ]
  | .error _ => false

#guard match compress 1 "aaaa".toUTF8 with
  | .ok z => z == ByteArray.mk #[
  0x42, 0x5a, 0x68, 0x31, 0x31, 0x41, 0x59, 0x26, 0x53, 0x59, 0x88, 0x12,
  0x33, 0xa6, 0x00, 0x00, 0x02, 0x41, 0x00, 0x40, 0x00, 0x20, 0x00, 0x20,
  0x00, 0x21, 0x00, 0x82, 0x0b, 0x17, 0x72, 0x45, 0x38, 0x50, 0x90, 0x88,
  0x12, 0x33, 0xa6
 ]
  | .error _ => false

#guard match compress 5 "aaaa".toUTF8 with
  | .ok z => z == ByteArray.mk #[
  0x42, 0x5a, 0x68, 0x35, 0x31, 0x41, 0x59, 0x26, 0x53, 0x59, 0x88, 0x12,
  0x33, 0xa6, 0x00, 0x00, 0x02, 0x41, 0x00, 0x40, 0x00, 0x20, 0x00, 0x20,
  0x00, 0x21, 0x00, 0x82, 0x0b, 0x17, 0x72, 0x45, 0x38, 0x50, 0x90, 0x88,
  0x12, 0x33, 0xa6
 ]
  | .error _ => false

#guard match compress 9 "aaaa".toUTF8 with
  | .ok z => z == ByteArray.mk #[
  0x42, 0x5a, 0x68, 0x39, 0x31, 0x41, 0x59, 0x26, 0x53, 0x59, 0x88, 0x12,
  0x33, 0xa6, 0x00, 0x00, 0x02, 0x41, 0x00, 0x40, 0x00, 0x20, 0x00, 0x20,
  0x00, 0x21, 0x00, 0x82, 0x0b, 0x17, 0x72, 0x45, 0x38, 0x50, 0x90, 0x88,
  0x12, 0x33, 0xa6
 ]
  | .error _ => false

namespace Bzip2.Test.ByteExact

/-- The 1000-byte pattern of `generate.py`'s `root1000`: the high half of a 32-bit linear
congruential generator. -/
def pattern1000 : ByteArray := Id.run do
  let mut state : UInt32 := 1
  let mut out := ByteArray.empty
  for _ in [0:1000] do
    state := state * 1103515245 + 12345
    out := out.push ((state >>> 16) &&& 255).toUInt8
  return out

/-- `data` repeated `n` times. -/
def repeatBytes (data : ByteArray) (n : Nat) : ByteArray := Id.run do
  let mut out := ByteArray.empty
  for _ in [0:n] do
    out := out ++ data
  return out

/-- The bytes of the hex string `s`, two digits each. -/
def ofHex (s : String) : ByteArray := Id.run do
  let digit (c : Char) : UInt8 := if c.toNat < 58 then (c.toNat - 48).toUInt8
    else (c.toNat - 87).toUInt8
  let mut out := ByteArray.empty
  let mut high : Option UInt8 := none
  for c in s.toList do
    match high with
    | none => high := some (digit c)
    | some h =>
      out := out.push (h * 16 + digit c)
      high := none
  return out

/-- The vendored `bzip2 -9` stream of `abab-under`, as hex. -/
def abUnder : String :=
  "425a68393141592653594dd253e50009c301003000200030804d461542b0aa15c5dc914e1424137494f940"

/-- The vendored `bzip2 -9` stream of `abab-over`, as hex. -/
def abOver : String :=
  "425a6839314159265359b0a2884b000abd81003000200030804d46a0496a0497177245385090b0a2884b"

/-- The vendored `bzip2 -9` stream of `same-under`, as hex. -/
def sameUnder : String :=
  "425a683931415926535900f427910000158900900020000008200030cc0529a71aa362a3c5dc914e1424003d"
  ++ "09e440"

/-- The vendored `bzip2 -9` stream of `same-over`, as hex. -/
def sameOver : String :=
  "425a6839314159265359facf8a92000017a1008000a0000008200030cc0529a71a936293c5dc914e14243eb3"
  ++ "e2a480"

/-- The vendored `bzip2 -9` stream of `pattern1000-under`, as hex. -/
def patternUnder : String :=
  "425a68393141592653597215927a000dfd7ffffffeffffffffffffbfffffffffffffffefffff7fffffffbfff"
  ++ "ffffffffbbffffe00a1f00000000000000000000400000001a0000000341a000000000000001a00000000000"
  ++ "000000000000000006800400000001a0000000341a000000000000001a000000000000000000000000000068"
  ++ "00400000001a0000000341a000000000000001a00000000000000000000000000006800400000001a0000000"
  ++ "341a000000000000001a00000000000000000000000000006800400000001a0000000341a000000000000001"
  ++ "a000000000000000000000000000068000a555513d346814d84d4f0d29e29b06899278693c934ca6c3200a7e"
  ++ "a7a26004d349e53d4f1a644cd29e693009e5304d34f5194f53d18c427a9e94f14f349e89e91e4009a9b64342"
  ++ "68da49e341a653d354d9a4d4477d1ac46f91be47711bc478f1ba477f18b8e1e3888e0a3231e0c6a91818d047"
  ++ "8f1ce47b91e647f28d1c6d31e1c67a3a28e563668f2a3bb8e5a3678c646e71cc464a3598f223848c846c11ed"
  ++ "c7db8c3460a3e48e9e36f8c5c6063c08d6e3728f9d1dcc6ef1b1c6f11808c0473318a8d523b38fbf1f9e3f9a"
  ++ "38d8f463edc61a32d1ce46a51f3e32b1c7c6263b88dba3f2465e36e8eba37f8f263091fdd1ebc68e3031b9c7"
  ++ "231ae46ed1be47f18e3a3608d723aa8ed63151a28e6e3c18f823071d5c78519a8d147791b147151c347c318b"
  ++ "8cac60235e8f4a3a28f363f5c66e3958cf47651828ccc77b1e646fd1c146263588e223868dd63798d663b68c"
  ++ "c463a3471908d9a3818ea63471a08fd71fe91ffd1f147c71ca47bd1c6c7d78e2634f1a38fbf1988d9235d8e4"
  ++ "23938fd51ae47391de46a51d4465635d8e7e36b8ece3a08cb47891d6c66e3888f6e33d19d8dfa3998e9e33d1"
  ++ "938de23b847211d9477b1828dca3471f346fb1e247e98dfa3988eea30f1bb46bf1ba47f38e0a3568d3464630"
  ++ "91928c3c73f1ecc7bd1e547a51cf47471d546a23d68c7c7191cd46e31988e0e3271ebc7851bac7991da47231"
  ++ "968cec7391ea47211f863728cdc7651b6c64a3231ae46763aa8ca46623818fb519c8e4a3bb8daa35e8ff58eb"
  ++ "23b78e5e34d1f047ee8e8e3b08c1c68e3fce3c98d6e36e8f6e33f1dc47ab1e046163a88cfc7a11948ec234f1"
  ++ "ffb1a18fc11f8e3618d147e28eea31d1e8476d1d3c6163431b8c6e51eec7ed8fcd1e7c6ab1d046b11bfc74b1"
  ++ "af46623708dea3ce8cec7c51f4e3c18dee3a68dc23eb46323ce8f863dd8d9e35f8f8a3f0c72518d8efa38c8f"
  ++ "b91a58e723a28f963c98e2e3411efc6d718a8cd467a3c38eda3cb8c3c7de8f363568d963bf8ccc77f1bc47ab"
  ++ "1f3a37f8dea3d68e363908e663618e623548d8a3758dc23431dbc71d1898da23d78c2c65e3d58fb11938c5c7"
  ++ "2f1dc47b11e547031958f4a33719d8df23bf8fe91d9c7d28dfa3031fc63898d563e08fdf1e5460e3031e2c63"
  ++ "63431f563ab8d9e3b68cec7bb1de468a36c8f3e30d1fd23578e4e3f446223d38fb91c447f847371938e6a3ca"
  ++ "8e3e3c28feb18f8c746963618e5a3d08c647211ec46423568e963798f823bb8c7c63e3f046363858da23aa8f"
  ++ "dd1a18d9e3a48cdc7431e2c61e3a78f3e38f8d3c72f1978c546563ab8d2c6123331abc60e3171978e863431b"
  ++ "bc6663dc8f0a3ab8e5e3af8c946c91d747c71dcc7a51adc7071d3468e3808f363351888ece3f946923988f76"
  ++ "3451d2470d1ebc6c31c846c71d446723311c5467a34d1eb47891a08d346163888fa91838c5470d1b946a71db"
  ++ "c6c51bdc66a3cb8d446663471a58cb47ec8dde32d1dbc6023de8d5631b1cfc69a3d48c7c6663f7c7e28f1a30"
  ++ "b18a8d763a38fd319b8d246a71978ec63708df232d1dac7071d4c7c71d047d98d2c6af1bac7751c3c69e3111"
  ++ "ef465234f1908c746863d08d447cb1828c4c6a230318d8d4a3f8470b1ff91df47911a18c8469e38b8ca478b1"
  ++ "bec6dd1868d346c11c047d48f9a3271ebc7c31a58ec63d98d3c7311bb47cb1a88dea3ec46c118d8c9c78d1fd"
  ++ "63c68ca47b91c646f31de475f18b8e2631d1878e5a35f8e6e3fde3491f463b48c1473d1808e2635a8ccc7a71"
  ++ "b046ad1f8e3b98c3c70f1dfc6c31b346fb1ff31c6c6ab1ec46d51dd47291958fd91ee47b51fdf1c646b51b64"
  ++ "7071b7477f1eac6ab19c8f8e31f1cb46c71e9c7331e4479d1bb46163e8476f1c3c72b1958c346bf1838ce47d"
  ++ "08dae3f846eb1ac46d91e346223728e863091a88ffa8e0e3f2c6063b48cd465e34519f8e4e3808fad1d1c74d"
  ++ "1d7c79b1a08f5a3a98cf47b71a38ec23ab8e5235c8dfa3888efa3fe230d1a08cdc7b31908c947ea8f7e3191e"
  ++ "e466a3c38d346d31e5c7471ba46cb1f047e48f6a3b68dce30f1918ea63a48ce474b1d2c7e78f123ecc7591f7"
  ++ "63628f923de8e6630918c8d663f6c7831b547ad1efc7c91cec72b19f8d963d08f163051f463948db23c78f92"
  ++ "3ad8c046723648cac7e88f6637b8d9a33519f8e0a3b18d763938f1e3df8fcd19d8f0e3b68cb47a91a58fff8d"
  ++ "9a3171958da639e8dd23491bec7b11cd476b1c2c7bd1c2467a3718ee63be8ccc62231b1b7c6b11eec6d11c0c"
  ++ "6863391c5474b1d8469e39b8dba3798d1c7031ee47731f7a3eac7d78f6a3251948c5c77b1cbc7811c8c73b1f"
  ++ "6a3eec7091948eba36f8daa34d1a48dea3538f463491988c8c6ad1c947d28e763d08ff68e823331d646763ac"
  ++ "8c747871898f9f1f2c6423678e9238b8f4a3638f2a3578db63a98ef23af8dea30718e8e6e3af8ef63111878c"
  ++ "647f8c7a31e3463a37a8eb63331ea467e33f1f2476f1f4e3091938f8a30b1d746ef1f3475b1918fcb1b0c622"
  ++ "3c98e4e3648f9a30d1d0c6b51d6471d1b6c6263fb0bb9229c2848390ac93d0"

/-- The vendored `bzip2 -9` stream of `pattern1000-over`, as hex. -/
def patternOver : String :=
  "425a6839314159265359c2f4c1fe001114fffffffeffffffffffffbfffffffffffffffefffff7fffffffbfff"
  ++ "ffffffffbbffffe00a1e00000000000000000000800000003400000006834000000000000003400000000000"
  ++ "00000000000000000d00080000000340000000683400000000000000340000000000000000000000000000d0"
  ++ "0080000000340000000683400000000000000340000000000000000000000000000d00080000000340000000"
  ++ "683400000000000000340000000000000000000000000000d00026aaaa89e9a340a6c26a78694f14d8344c93"
  ++ "c349e49a6536190053f53d1300269a4f29ea78d3226694f349804f298269a7a8ca7a9e8c6213d4f4a78a79a4"
  ++ "f44f48f2004d4db21a1346d24f1a0d329e9aa6cd2200000000d00000001a0d000000000000000d0000000000"
  ++ "00000000000000000034006a0bbe2d60b7c2df0bb82de0bc72dd0bbf2c5970e5c417045912f04b542c09680b"
  ++ "c72e70bdc2f30bf9168cb692f0cb3c5d1172a5b317945dd972c5b39630b732e60b245ac97905c21640b602f6"
  ++ "cbed9618b045f2174e5b7962cb025e016b65b917ce2ee4b772d8cb782c01600b992c516a85d997df2fce5fce"
  ++ "2e34bd12fb65862cb17385a917cf2ca971e5892ee0b6e2fc85972db8bae2dfcbc92c217f717ae5a32c096e65"
  ++ "c896b85bb16f85fc4b8e2d80b5c2ea8bb52c51688b9b2f04be02c197565e11668b445de16c45c5170c5f0962"
  ++ "cb2a5802d78bd22e88bcd2fd659b2e54b3c5d91608b325de97985bf17045892d60b882e18b752de4b592ed8b"
  ++ "3058e2d19640b662e04ba92d19680bf597fa17ff17c45f197285ef171a5f5cb892d3968cbef9660b642d74b9"
  ++ "02e4cbf516b85ce17785a917505952d74b9f2dacbb32e80b2c5e2175a59b2e20bdb2cf1674b7e2e64ba72cf1"
  ++ "64cb782ee22e40bb22ef4b045b9168cbe62df4bc42fd25bf17305dd161cb762d7cb742fe65c116ac5a62c896"
  ++ "10b245872e7cbd92f78bca2f48b9e2e8cbaa2d417ac58f2e30b9a2dc4b305c1964cbd72f08b752f30bb42e44"
  ++ "b2c59d2e70bd42e40bf096e459b2ec8b6d2c91644b5c2ce97545942cc17025f68b385c917765b516bc5fea5d"
  ++ "6176e5cb9698be02fdc5d197605832d197f997925ad96dc5ed967cbb82f54bc02c2975059f2f40b285d8169c"
  ++ "bff4b425f80bf196c25a22fc45dd1638bd02ed8ba72c29684b712dc8bdd2fda5f98bcf2d54ba02d60b7f2e94"
  ++ "b5e2cc16e05bd179c59d2f88be997825bd974c5b817d62c6179c5f097ba5b396be5f117e12e48b1a5df17185"
  ++ "f70b4a5ce17445f297925c59680bdf2dacb1459a2cf17865db17965872fbc5e696ac5b2977e5992efcb782f5"
  ++ "4be716fe5bd17ac5c697205cc96c25cc16a85b116ea5b81684bb72e38b125b417ae5852cb97aa5f60b2658b2"
  ++ "e5cbb82f60bca2e04b2a5e9166cb3a5be177e5fd0bb32fa45bf1604bf897125aa97c05fbcbca2c19604bc52c"
  ++ "69684bea97565b3976c59d2f74bbc2d116d85e79618bfa16ae5c997e82c417a65f70b882ff02e6cb265cd179"
  ++ "45c797845fd4b1e58e2d296c25cb17a058c2e40bd82c816ac5d296f25f0177658f2c797e02c6970a5b417545"
  ++ "fb8b425b3974859b2e84bc52c3974e5e7971e5a72e5cb2e58a2ca97565a52c21664b572c1962cb2e5d09684b"
  ++ "772cc97b85e117565cb975e5922d90bae2f8cbb92f48b5b2e0cba62d197005e69668b105d997f22d217305ee"
  ++ "9688ba42e18bd72d84b902d8cba82ce1660b8a2cf1698bd62f10b405a62c297105f50b0658a2e18b722d4cbb"
  ++ "72d88b7b2cd17965a82cc968cb4a5962fd85bb9658bb72c017bc5aa9634b9f2d317a858f2cc97ef2fc45e316"
  ++ "14b145ae97465fa4b365a42d4cb2e5d896e05be1658bb52e0cba92f8cba02fb25a52d5cb752ee8b872d39620"
  ++ "bde2ca169cb2058e2d097a05a82f94b045892d41604b1a5a917f02e14bff0bbe2f20b425902d397165942f14"
  ++ "b7d2db8b0c5a62d80b802fa85f3164cbd72f84b4a5d897b25a72e60b762f94b505bd17d82d80b1a5932f18bf"
  ++ "a978c5942f70b8c2de4bbc2ebcb165c49638b0e5cb16be5cd97fb9690be897685822e78b005c496b45992f4c"
  ++ "b602d58bf197725872e1cbbf2d84b662df4bfe4b8d2d54bd82da8bba2e50b2a5fb0bdc2f68bfbcb8c2d68b6c"
  ++ "2e0cb6e2efcbd52d54b385f1963cb962d8cbd32e64bc82f38b762c297d02edcb872e54b2a5862d7cb0659c2f"
  ++ "a05b597f02dd4b582db0bc62c416e45d09610b505ff45c197e52c0976859a2cb9688b3e5c997005f58ba32e9"
  ++ "8baf2f34b405eb175259e2f6cb465d817565ca16b85bf17105df17fc1618b4059b2f64b205922fd45ef9630b"
  ++ "dc2cd17865a62da4bcb2e8cb742d94be02fc85ed176c5b9961cb225d4974859c2e94ba52fce5e217d92eb0be"
  ++ "e96c45f217bc5cc9610b185ac97ed2f04b6a2f58bdf2f90b9d2e54b3e5b297a05e29608be897285b6178e5f2"
  ++ "175a5802ce16c85952fd05ec96f65b31668b3e5c117625ae97265e397be5f98b3a5e1976c5962f50b4a5ffe5"
  ++ "b3162cb2a5b4973c5ba1690b7d2f60b9a2ed4b852f78b842cf16e25dc977c5992c41634b6f2d60bdd2da0b81"
  ++ "2d09670b8a2e94bb02d397365b716f25a32e04bdc2ee4bef17d52fae5ed1648b2858b2ef4b972f00b912e74b"
  ++ "ed17dd2e10b285d716de5b51698b485bd16a65e89690b305912d58b922fa45ce97a05fec5d01664bac2ce975"
  ++ "858e2f0cb125f3cbe52c816ce5d217165e916c65e516ae5b697525de175e5bd160cb1c5cd975e5de9620b0e5"
  ++ "8c2ff12f44bc62c716f45d69664bd42cf967cbe42edcbe99610b265f11614bae2ddcbe62eb4b225f94b612c4"
  ++ "17925c996c85f31618ba12d68bac2e38b6d2c497f6177245385090c2f4c1fe"

/-- The vendored stream at `level`: the level 9 stream `hex` with the level digit set. -/
def golden (level : Nat) (hex : String) : ByteArray :=
  (ofHex hex).set! 3 (48 + level).toUInt8

/-- `compress level data` succeeds with exactly the bytes `expected`. -/
def agrees (level : Nat) (data expected : ByteArray) : Bool :=
  match compress level data with
  | .ok z => z == expected
  | .error _ => false

#guard (ofHex "00ff10a5").data == #[0, 255, 16, 165]
#guard (golden 5 "425a68393141").data == #[0x42, 0x5a, 0x68, 0x35, 0x31, 0x41]

#guard agrees 1 (repeatBytes "ab".toUTF8 4999) (golden 1 abUnder)
#guard agrees 5 (repeatBytes "ab".toUTF8 4999) (golden 5 abUnder)
#guard agrees 9 (repeatBytes "ab".toUTF8 4999) (golden 9 abUnder)

#guard agrees 1 (repeatBytes "ab".toUTF8 5500) (golden 1 abOver)
#guard agrees 5 (repeatBytes "ab".toUTF8 5500) (golden 5 abOver)
#guard agrees 9 (repeatBytes "ab".toUTF8 5500) (golden 9 abOver)

#guard agrees 1 (repeatBytes "a".toUTF8 9999) (golden 1 sameUnder)
#guard agrees 5 (repeatBytes "a".toUTF8 9999) (golden 5 sameUnder)
#guard agrees 9 (repeatBytes "a".toUTF8 9999) (golden 9 sameUnder)

#guard agrees 1 (repeatBytes "a".toUTF8 11000) (golden 1 sameOver)
#guard agrees 5 (repeatBytes "a".toUTF8 11000) (golden 5 sameOver)
#guard agrees 9 (repeatBytes "a".toUTF8 11000) (golden 9 sameOver)

#guard agrees 1 (repeatBytes pattern1000 9) (golden 1 patternUnder)
#guard agrees 5 (repeatBytes pattern1000 9) (golden 5 patternUnder)
#guard agrees 9 (repeatBytes pattern1000 9) (golden 9 patternUnder)

#guard agrees 1 (repeatBytes pattern1000 11) (golden 1 patternOver)
#guard agrees 5 (repeatBytes pattern1000 11) (golden 5 patternOver)
#guard agrees 9 (repeatBytes pattern1000 11) (golden 9 patternOver)

end Bzip2.Test.ByteExact
